import LeanUI.Defs
import LeanUI.Kernel
import LeanUI.V2Defs
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
import LeanUI.Widgets.RichText
/-!
# LeanUI.Widgets.CodeBlock — Virtualized syntax-highlighted source view (`0` FFI)

Pure `CodeBlockSpec` view. Visible rows come only from
`LeanUI.V2.clampLineSlice` (`sliceInBounds` is kernel-proved). Offscreen rows are
spacer boxes, so a 10,000-line file constructs only the visible `WidgetNode`s.
Line numbers are tabular `Lilex` (`Theme.codeText`) and right-padded. Focus chrome
is the quiet `1px` `--focus-border` (`quietFocusChrome.borderWidth`, `0` outer halo
via `Kernel.focusBorder`).
-/
namespace LeanUI.Widgets

/-- Virtualized source view. `lines` holds pre-tokenized rows; `tokenizeSourceLine`
fills them when the caller has only source text. -/
structure CodeBlockSpec where
  codeBlockId : Option WidgetId := none
  copyButtonId : Option WidgetId := none
  language : String := "lean"
  title : String := ""
  lines : Array (List CodeToken) := #[]
  startLine : Nat := 0
  visibleLineCount : Nat := 80
  firstLineNumber : Nat := 1
  highlightedLines : List Nat := []
  focusedId : Option WidgetId := none
  deriving Repr, Inhabited

/-- Quiet focus ring: `1px` border, `0` outer halo (`Kernel.focusBorder` paints no halo). -/
@[inline] def codeFocusBorderWidth : SubPx :=
  pxToSub LeanUI.V2.quietFocusChrome.borderWidth

/-- `true` when `wid` is the keyboard focus and the quiet ring should show. -/
@[inline] def codeWidgetFocused (focusedId wid : Option WidgetId) : Bool :=
  match focusedId, wid with
  | some f, some w => f == w
  | _, _ => false

/-- Right-pad `s` with spaces out to `width` so tabular `Lilex` gutters share a column. -/
def padLeft (width : Nat) (s : String) : String :=
  let rec go : Nat → String → String
    | 0, acc => acc
    | n + 1, acc =>
      if acc.length >= width then acc else go n (" " ++ acc)
  go width s

/-- Language badge label. Empty languages read as `text`. -/
@[inline] def codeLanguageLabel (language : String) : String :=
  if language.isEmpty then "text" else language

/-- Header title: optional filename, then the language badge. -/
def codeHeaderTitle (language title : String) : String :=
  let lang := codeLanguageLabel language
  if title.isEmpty then lang else title ++ "  ·  " ++ lang

/-! ## Total source tokenizer

`tokenizeSourceLine` is structural recursion on the remaining character list, so it
terminates on every finite line. It classifies Lean 4, C11, Python, and Shell. -/

private def isIdentStart (c : Char) : Bool :=
  ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || c == '_'

private def isIdentCont (c : Char) : Bool :=
  isIdentStart c || ('0' <= c && c <= '9') || c == '\''

private def isDigitChar (c : Char) : Bool :=
  '0' <= c && c <= '9'

private def isHexChar (c : Char) : Bool :=
  isDigitChar c || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F')

private def isOpChar (c : Char) : Bool :=
  match c with
  | '+' | '-' | '*' | '/' | '%' | '=' | '<' | '>' | '!' | '&' | '|' | '^' | '~'
  | '?' | ':' | '.' | ',' | ';' | '@' | '#' | '$' | '\\' => true
  | _ => false

/-- Take a maximal identifier. Fuel is the input length, so the scan is total. -/
private def takeIdent (fuel : Nat) (cs : List Char) : String × List Char :=
  match fuel, cs with
  | 0, cs => ("", cs)
  | _ + 1, [] => ("", [])
  | n + 1, c :: rest =>
    if isIdentCont c then
      let (more, tail) := takeIdent n rest
      (String.ofList [c] ++ more, tail)
    else
      ("", c :: rest)

/-- Take a maximal digit (or hex) run. -/
private def takeNumber (hex : Bool) (fuel : Nat) (cs : List Char) : String × List Char :=
  match fuel, cs with
  | 0, cs => ("", cs)
  | _ + 1, [] => ("", [])
  | n + 1, c :: rest =>
    let ok := if hex then isHexChar c else isDigitChar c || c == '.' || c == '_'
    if ok then
      let (more, tail) := takeNumber hex n rest
      (String.ofList [c] ++ more, tail)
    else
      ("", c :: rest)

/-- Take characters until `stop`, keeping the closer when it is present. -/
private def takeUntil (stop : Char) (fuel : Nat) (cs : List Char) : String × List Char :=
  match fuel, cs with
  | 0, cs => ("", cs)
  | _ + 1, [] => ("", [])
  | n + 1, c :: rest =>
    if c == stop then
      (String.ofList [c], rest)
    else if c == '\\' then
      match rest with
      | [] => ("\\", [])
      | e :: more =>
        let (body, tail) := takeUntil stop n more
        ("\\" ++ String.ofList [e] ++ body, tail)
    else
      let (body, tail) := takeUntil stop n rest
      (String.ofList [c] ++ body, tail)

/-- Take a run of the same role so adjacent plain/operator glyphs stay one token. -/
private def takeWhile (p : Char → Bool) (fuel : Nat) (cs : List Char) : String × List Char :=
  match fuel, cs with
  | 0, cs => ("", cs)
  | _ + 1, [] => ("", [])
  | n + 1, c :: rest =>
    if p c then
      let (more, tail) := takeWhile p n rest
      (String.ofList [c] ++ more, tail)
    else
      ("", c :: rest)

private def hasKeyword (kws : List String) (word : String) : Bool :=
  kws.any (· == word)

/-- Lean 4 keywords highlighted by the fallback tokenizer. -/
private def leanKeywords : List String :=
  ["theorem", "lemma", "def", "structure", "inductive", "class", "instance",
   "namespace", "section", "end", "import", "open", "export", "variable",
   "by", "match", "with", "where", "let", "have", "show", "if", "then", "else",
   "fun", "return", "do", "for", "in", "mut", "private", "protected", "partial",
   "noncomputable", "axiom", "opaque", "abbrev", "deriving"]

/-- Lean 4 type-name keywords. -/
private def leanTypes : List String :=
  ["Type", "Prop", "Sort", "Nat", "Int", "String", "Bool", "Option", "List",
   "Array", "Unit", "True", "False"]

/-- C11 keywords. -/
private def cKeywords : List String :=
  ["auto", "break", "case", "char", "const", "continue", "default", "do",
   "double", "else", "enum", "extern", "float", "for", "goto", "if", "inline",
   "int", "long", "register", "restrict", "return", "short", "signed", "sizeof",
   "static", "struct", "switch", "typedef", "union", "unsigned", "void",
   "volatile", "while", "_Bool", "_Complex", "_Imaginary"]

/-- C11 type-name keywords. -/
private def cTypes : List String :=
  ["char", "double", "float", "int", "long", "short", "signed", "unsigned",
   "void", "struct", "union", "enum", "_Bool"]

/-- Python keywords. -/
private def pyKeywords : List String :=
  ["False", "None", "True", "and", "as", "assert", "async", "await", "break",
   "class", "continue", "def", "del", "elif", "else", "except", "finally", "for",
   "from", "global", "if", "import", "in", "is", "lambda", "nonlocal", "not",
   "or", "pass", "raise", "return", "try", "while", "with", "yield"]

/-- Python builtins treated as type names. -/
private def pyTypes : List String :=
  ["int", "str", "bool", "list", "dict", "set", "tuple", "float", "bytes", "object"]

/-- Shell keywords. -/
private def shKeywords : List String :=
  ["if", "then", "else", "elif", "fi", "case", "esac", "for", "while", "until",
   "do", "done", "in", "function", "select", "time", "coproc"]

/-- Which keyword / type tables a language name selects. Unknown languages stay plain. -/
private def languageTables (language : String) : List String × List String × String :=
  let lang := language.toLower
  if lang == "lean" || lang == "lean4" then (leanKeywords, leanTypes, "lean")
  else if lang == "c" || lang == "c11" || lang == "h" || lang == "cc" then (cKeywords, cTypes, "c")
  else if lang == "python" || lang == "py" then (pyKeywords, pyTypes, "python")
  else if lang == "shell" || lang == "sh" || lang == "bash" || lang == "zsh" then
    (shKeywords, [], "shell")
  else ([], [], "plain")

private def classifyWord (keywords types : List String) (word : String) : SyntaxRole :=
  if hasKeyword keywords word then .keyword
  else if hasKeyword types word then .typeName
  else if word.length > 0 && word.front.isUpper then .typeName
  else .plain

/-- C block comment body, including the closing `*/` when present. Fuel bounds the scan. -/
private def takeBlockComment (fuel : Nat) (cs : List Char) : String × List Char :=
  match fuel, cs with
  | 0, cs => ("", cs)
  | _ + 1, [] => ("", [])
  | n + 1, a :: rest =>
    match rest with
    | [] => (String.ofList [a], [])
    | b :: more =>
      if a == '*' && b == '/' then ("*/", more)
      else
        let (body, tail) := takeBlockComment n rest
        (String.ofList [a] ++ body, tail)

/-- One token step. Fuel is the remaining length; every branch consumes at least one character. -/
private def scanStep (family : String) (keywords types : List String) (fuel : Nat)
    (chars : List Char) : CodeToken × List Char :=
  match chars with
  | [] => ({ text := "", role := .plain }, [])
  | c :: cs =>
    let n := fuel
    if c == ' ' || c == '\t' then
      let (ws, tail) := takeWhile (fun d => d == ' ' || d == '\t') n (c :: cs)
      ({ text := ws, role := .plain }, tail)
    else if family == "lean" && c == '-' && cs.head? == some '-' then
      ({ text := String.ofList (c :: cs), role := .comment }, [])
    else if (family == "c" || family == "python") && c == '/' && cs.head? == some '/' then
      ({ text := String.ofList (c :: cs), role := .comment }, [])
    else if family == "python" && c == '#' then
      ({ text := String.ofList (c :: cs), role := .comment }, [])
    else if family == "shell" && c == '#' then
      ({ text := String.ofList (c :: cs), role := .comment }, [])
    else if family == "c" && c == '/' && cs.head? == some '*' then
      let (body, tail) := takeBlockComment n cs.tail!
      ({ text := "/*" ++ body, role := .comment }, tail)
    else if c == '"' || c == '\'' then
      let (body, tail) := takeUntil c n cs
      ({ text := String.ofList [c] ++ body, role := .stringLit }, tail)
    else if family == "python" && c == 'f' && (cs.head? == some '"' || cs.head? == some '\'') then
      match cs with
      | q :: rest =>
        let (body, tail) := takeUntil q n rest
        ({ text := "f" ++ String.ofList [q] ++ body, role := .stringLit }, tail)
      | [] => ({ text := "f", role := .plain }, [])
    else if c == '0' && (cs.head? == some 'x' || cs.head? == some 'X') then
      let mark := cs.head!
      let (digits, tail) := takeNumber true n cs.tail!
      ({ text := "0" ++ String.ofList [mark] ++ digits, role := .numberLit }, tail)
    else if isDigitChar c then
      let (digits, tail) := takeNumber false n (c :: cs)
      ({ text := digits, role := .numberLit }, tail)
    else if isIdentStart c then
      let (word, tail) := takeIdent n (c :: cs)
      ({ text := word, role := classifyWord keywords types word }, tail)
    else if family == "shell" && c == '$' then
      match cs with
      | '{' :: rest =>
        let (body, tail) := takeUntil '}' n rest
        ({ text := "${" ++ body, role := .operator }, tail)
      | v :: rest =>
        if isIdentStart v then
          let (word, tail) := takeIdent n (v :: rest)
          ({ text := "$" ++ word, role := .operator }, tail)
        else
          ({ text := "$", role := .operator }, cs)
      | [] => ({ text := "$", role := .operator }, [])
    else if isOpChar c || c == '(' || c == ')' || c == '[' || c == ']' || c == '{' || c == '}' then
      let (ops, tail) := takeWhile isOpChar n (c :: cs)
      if ops.isEmpty then
        ({ text := String.ofList [c], role := .operator }, cs)
      else
        ({ text := ops, role := .operator }, tail)
    else
      ({ text := String.ofList [c], role := .plain }, cs)

/-- `true` when `tail` is a strict suffix of `cs` (at least one character was consumed). -/
private def consumed (cs tail : List Char) : Bool :=
  match cs with
  | [] => false
  | _ :: rest => rest == tail || consumed rest tail

/-- Scan a whole line. Fuel decreases on every token, so the scan is total. -/
private def scanLine (family : String) (keywords types : List String)
    (fuel : Nat) (cs : List Char) : List CodeToken :=
  match fuel, cs with
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, cs =>
    let (tok, tail) := scanStep family keywords types (n + 1) cs
    if tok.text.isEmpty || !consumed cs tail then [tok]
    else tok :: scanLine family keywords types n tail

/-- Total pure syntax tokenizer for one source line.
Supports Lean 4 (`theorem`, `def`, `structure`, `inductive`, `namespace`, `import`,
`by`, `match`, `--` comments, strings, numbers), C11, Python, and Shell. -/
def tokenizeSourceLine (language : String) (line : String) : List CodeToken :=
  let (keywords, types, family) := languageTables language
  let chars := line.toList
  let tokens := scanLine family keywords types (chars.length + 1) chars
  tokens.filter (fun t => !t.text.isEmpty)

/-- Tokenize every source line. Callers that already hold `CodeToken` rows skip this. -/
def tokenizeSource (language : String) (lines : List String) : Array (List CodeToken) :=
  (lines.map (tokenizeSourceLine language)).toArray

/-- Highlight color for a source line number (`1`-based). -/
@[inline] def codeLineHighlighted (highlighted : List Nat) (lineNo : Nat) : Bool :=
  highlighted.any (· == lineNo)

/-- One source row: tabular gutter plus highlighted runs. -/
def buildCodeLineRow (theme : Theme) (availW : SubPx) (gutterW : SubPx)
    (lineNo : Nat) (highlighted : Bool) (tokens : List CodeToken) : WidgetNode :=
  let pal := theme.palette
  let lineH := theme.typo.lineBase
  let gutterStyle : TextStyle :=
    { (Theme.codeText theme) with
      sizeSub := theme.typo.xs
      color := if highlighted then pal.textPrimary else pal.textMuted }
  let bg := if highlighted then pal.elevatedSurface else pal.codeBg
  let gutter :=
    WidgetNode.text
      (BoxStyle.row 0 |>.withFixedSize gutterW lineH |>.withJustify .end_)
      theme.typo.lineTight
      [synthInlineRun gutterStyle (padLeft 4 (toString lineNo) ++ " ") false false]
  let runs := codeTokensToRuns theme tokens
  let code :=
    WidgetNode.text
      (BoxStyle.row 0 |>.withFixedSize (availW - gutterW - pxToSub 16) lineH)
      lineH
      runs
  WidgetNode.box
    (BoxStyle.row (pxToSub 8)
      |>.withAlign .center
      |>.withPadding (Edges.xy (pxToSub 8) 0)
      |>.withFixedSize availW lineH
      |>.withBg bg)
    [gutter, code]

/-- Offscreen spacer. Height is `rowCount * lineHeight`; no child rows are built. -/
def buildCodeSpacer (availW lineH : SubPx) (rowCount : Nat) (bg : Color) : WidgetNode :=
  WidgetNode.box
    (BoxStyle.col 0 |>.withFixedSize availW (rowCount * lineH) |>.withBg bg)
    []

/-- Visible window of a `CodeBlockSpec`, always inside the file (`clampLineSlice`). -/
@[inline] def codeBlockSlice (spec : CodeBlockSpec) : LeanUI.V2.LineSlice :=
  LeanUI.V2.clampLineSlice spec.lines.size spec.startLine spec.visibleLineCount

/-- Header bar: language badge, optional filename, focusable Copy button. -/
def buildCodeBlockHeader (theme : Theme) (availW : SubPx) (spec : CodeBlockSpec) : WidgetNode :=
  let pal := theme.palette
  let headerH : SubPx := pxToSub 32
  let langStyle := Theme.mutedText theme
  let titleStyle : TextStyle := { (Theme.codeText theme) with sizeSub := theme.typo.xs, color := pal.textSecondary }
  let langBadge : WidgetNode :=
    WidgetNode.rrect
      (BoxStyle.row 0
        |>.withAlign .center
        |>.withPadding (Edges.xy (pxToSub 6) (pxToSub 2))
        |>.withFixedSize (pxToSub 56) (pxToSub 18))
      pal.surface
      (CornerRadii.uniform theme.radiusSm)
      (BorderStyle.uniform theme.borderWidth pal.borderSubtle)
      [WidgetNode.text
        (BoxStyle.row 0 |>.withFixedSize (pxToSub 44) (pxToSub 14))
        theme.typo.lineTight
        [synthInlineRun langStyle (codeLanguageLabel spec.language) false false]]
  let titleNode : WidgetNode :=
    WidgetNode.text
      (BoxStyle.row 0 |>.withFixedSize (availW - pxToSub 160) (pxToSub 18))
      theme.typo.lineTight
      [synthInlineRun titleStyle (if spec.title.isEmpty then "" else spec.title) false false]
  let copyFocused := codeWidgetFocused spec.focusedId spec.copyButtonId
  let copyBorderW := if copyFocused then codeFocusBorderWidth else theme.borderWidth
  let copyBorderC := if copyFocused then pal.focusRing else pal.border
  let copyBtnRaw : WidgetNode :=
    WidgetNode.rrect
      (BoxStyle.row (pxToSub 4)
        |>.withAlign .center
        |>.withPadding (Edges.xy (pxToSub 8) (pxToSub 4))
        |>.withFixedSize (pxToSub 64) (pxToSub 22))
      pal.surface
      (CornerRadii.uniform theme.radiusSm)
      (BorderStyle.uniform copyBorderW copyBorderC)
      [WidgetNode.text
        (BoxStyle.row 0 |>.withFixedSize (pxToSub 48) (pxToSub 14))
        theme.typo.lineTight
        [synthInlineRun langStyle "Copy" false false]]
      spec.copyButtonId
  let copyBtn : WidgetNode :=
    match spec.copyButtonId with
    | some wid => WidgetNode.focusable wid copyBtnRaw
    | none => copyBtnRaw
  WidgetNode.rrect
    (BoxStyle.row (pxToSub 8)
      |>.withAlign .center
      |>.withJustify .spaceBetween
      |>.withPadding (Edges.xy (pxToSub 12) (pxToSub 5))
      |>.withFixedSize availW headerH)
    pal.elevatedSurface
    { topLeft := theme.radiusMd, topRight := theme.radiusMd, bottomRight := 0, bottomLeft := 0 }
    { widths := Edges.trbl 0 0 theme.borderWidth 0, color := pal.borderSubtle }
    [langBadge, titleNode, copyBtn]

/-- Build a virtualized code block. Only `slice.endLine - slice.startLine` rows are nodes.
Named apart from `RichText.buildCodeBlockWidget`, which the Wave 3 integrator still calls. -/
def buildVirtualCodeBlock (theme : Theme) (availW : SubPx) (spec : CodeBlockSpec) : WidgetNode :=
  let pal := theme.palette
  let headerH : SubPx := pxToSub 32
  let lineH := theme.typo.lineBase
  let slice := codeBlockSlice spec
  let topCount := slice.startLine
  let visible := slice.endLine - slice.startLine
  let bottomCount := spec.lines.size - slice.endLine
  let gutterW : SubPx := pxToSub 48
  let rowAt (offset : Nat) : WidgetNode :=
    let idx := slice.startLine + offset
    let lineNo := spec.firstLineNumber + idx
    let tokens := spec.lines[idx]?.getD []
    buildCodeLineRow theme availW gutterW lineNo (codeLineHighlighted spec.highlightedLines lineNo) tokens
  let visibleRows := (List.range visible).map rowAt
  let spacers : List WidgetNode :=
    (if topCount = 0 then [] else [buildCodeSpacer availW lineH topCount pal.codeBg])
      ++ visibleRows
      ++ (if bottomCount = 0 then [] else [buildCodeSpacer availW lineH bottomCount pal.codeBg])
  let bodyH := spec.lines.size * lineH + pxToSub 16
  let body : WidgetNode :=
    WidgetNode.box
      (BoxStyle.col 0
        |>.withPadding (Edges.xy 0 (pxToSub 8))
        |>.withFixedSize availW bodyH
        |>.withBg pal.codeBg)
      spacers
  let header := buildCodeBlockHeader theme availW spec
  let blockFocused := codeWidgetFocused spec.focusedId spec.codeBlockId
  let outerBorderW := if blockFocused then codeFocusBorderWidth else theme.borderWidth
  let outerBorderC := if blockFocused then pal.focusRing else pal.borderSubtle
  let frame :=
    WidgetNode.rrect
      (BoxStyle.col 0 |>.withFixedSize availW (headerH + bodyH))
      pal.codeBg
      (CornerRadii.uniform theme.radiusMd)
      (BorderStyle.uniform outerBorderW outerBorderC)
      [header, body]
      spec.codeBlockId
  match spec.codeBlockId with
  | some wid => WidgetNode.focusable wid frame
  | none => frame

end LeanUI.Widgets
