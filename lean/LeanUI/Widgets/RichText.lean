import LeanUI.Defs
import LeanUI.Kernel
import LeanUI.V2Defs
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
/-!
# LeanUI.Widgets.RichText — Markdown AST, Syntax-Highlighted `CodeBlock`, and KaTeX Math Boxes (`0` FFI)

Pure declarative rich-text widget builder supporting:
- Inline Markdown AST (`Text`, `Bold`, `Italic`, `InlineCode`, `Link`, `InlineMath`)
- Block Markdown AST (`Paragraph`, `Heading`, `CodeBlock`, `BlockQuote`, `BulletList`, `MathBlock`)
- Syntax-highlighted `CodeBlock` with language header bar and focusable copy button (`WidgetId`)
- KaTeX-style mathematical box layout (`Atom`, `Fraction`, `Superscript`, `Subscript`, `Radical`, `Delimited`, `Row`)
-/
namespace LeanUI.Widgets

/-- KaTeX-style mathematical expression AST for pure 2D box layout. -/
inductive MathExpr where
  | atom (text : String) (italic : Bool := true)
  | operator (op : String)
  | fraction (numer denom : MathExpr)
  | superscript (base sup : MathExpr)
  | subscript (base sub : MathExpr)
  | supSub (base sup sub : MathExpr)
  | radical (radicand : MathExpr)
  | delimited (leftDelim rightDelim : String) (inner : MathExpr)
  | row (items : List MathExpr)
  deriving Repr, Inhabited

/-- Syntax highlighting token category for `CodeBlock`. -/
inductive SyntaxRole where
  | plain
  | keyword
  | typeName
  | stringLit
  | numberLit
  | comment
  | operator
  | functionName
  deriving DecidableEq, Repr, Inhabited

/-- A single syntax-highlighted token span inside a `CodeBlock` line. -/
structure CodeToken where
  text : String
  role : SyntaxRole := .plain
  deriving DecidableEq, Repr, Inhabited

/-- Inline rich-text elements inside paragraphs, headings, blockquotes, and list items. -/
inductive RichInline where
  | text (content : String)
  | bold (content : String)
  | italic (content : String)
  | inlineCode (code : String)
  | link (label : String) (url : String) (linkId : Option WidgetId := none)
  | inlineMath (expr : MathExpr)
  deriving Repr, Inhabited

/-- Block-level Markdown / rich-text AST nodes. -/
inductive RichBlock where
  | paragraph (inlines : List RichInline)
  | heading (level : Nat) (inlines : List RichInline)
  | codeBlock (language : String) (lines : List (List CodeToken)) (copyButtonId : Option WidgetId := none)
  | blockQuote (blocks : List RichBlock)
  | bulletList (items : List (List RichInline))
  | mathBlock (expr : MathExpr)
  deriving Repr, Inhabited

/-- Deterministic pure fallback synthesizer turning a UTF-8 `String` into an `InlineRun`
when pre-shaped HarfBuzz glyphs are not provided. -/
def synthInlineRun (style : TextStyle) (text : String)
    (allowBreakAfter : Bool := true) (hardBreakAfter : Bool := false) : InlineRun :=
  let charAdv : SubPx := max (6 * subPerPx) (style.sizeSub / 2)
  let glyphs : List ShapedGlyph :=
    text.toList.mapIdx fun idx c => {
      glyphId := c.toNat
      cluster := idx
      xAdvance := charAdv
      isBreakOpportunity := c == ' '
      isHardBreak := c == '\n'
    }
  { glyphs := glyphs
    style := style
    allowBreakAfter := allowBreakAfter
    hardBreakAfter := hardBreakAfter
    isSynthetic := true }

/-- Map a `SyntaxRole` to its semantic theme color. -/
@[inline] def syntaxRoleColor (theme : Theme) : SyntaxRole → Color
  | .plain        => theme.palette.textPrimary
  | .keyword      => theme.palette.accent
  | .typeName     => theme.palette.diffHunkText
  | .stringLit    => theme.palette.diffAddText
  | .numberLit    => theme.palette.warning
  | .comment      => theme.palette.textMuted
  | .operator     => theme.palette.textSecondary
  | .functionName => theme.palette.focusRing

/-- Convert a list of `CodeToken`s into styled `InlineRun`s. -/
def codeTokensToRuns (theme : Theme) (tokens : List CodeToken) : List InlineRun :=
  let baseStyle := Theme.codeText theme
  tokens.map fun tok =>
    let tokStyle : TextStyle := {
      baseStyle with
      color := syntaxRoleColor theme tok.role
      weight := if tok.role == .keyword then 600 else 400
      italic := tok.role == .comment
    }
    synthInlineRun tokStyle tok.text false false

/-- Measure approximate width and height in `SubPx` of a `MathExpr` at font size `fontSizeSub`. -/
def measureMathExpr (fontSizeSub : SubPx) : MathExpr → SubPx × SubPx
  | .atom txt _ =>
    let charW := max (pxToSub 6) (fontSizeSub / 2)
    (max charW (txt.length * charW), fontSizeSub + pxToSub 4)
  | .operator op =>
    let charW := max (pxToSub 6) (fontSizeSub / 2)
    (op.length * charW + pxToSub 8, fontSizeSub + pxToSub 4)
  | .fraction numer denom =>
    let subFont := max (pxToSub 9) ((fontSizeSub * 3) / 4)
    let (nw, nh) := measureMathExpr subFont numer
    let (dw, dh) := measureMathExpr subFont denom
    (max nw dw + pxToSub 10, nh + dh + pxToSub 8)
  | .superscript base sup =>
    let subFont := max (pxToSub 8) ((fontSizeSub * 2) / 3)
    let (bw, bh) := measureMathExpr fontSizeSub base
    let (sw, sh) := measureMathExpr subFont sup
    (bw + sw + pxToSub 2, max bh (sh + fontSizeSub / 2))
  | .subscript base sub =>
    let subFont := max (pxToSub 8) ((fontSizeSub * 2) / 3)
    let (bw, bh) := measureMathExpr fontSizeSub base
    let (sw, sh) := measureMathExpr subFont sub
    (bw + sw + pxToSub 2, max bh (sh + fontSizeSub / 2))
  | .supSub base sup sub =>
    let subFont := max (pxToSub 8) ((fontSizeSub * 2) / 3)
    let (bw, bh) := measureMathExpr fontSizeSub base
    let (supW, supH) := measureMathExpr subFont sup
    let (subW, subH) := measureMathExpr subFont sub
    (bw + max supW subW + pxToSub 2, max bh (supH + subH + pxToSub 2))
  | .radical radicand =>
    let (rw, rh) := measureMathExpr fontSizeSub radicand
    (rw + pxToSub 12, rh + pxToSub 6)
  | .delimited l r inner =>
    let (iw, ih) := measureMathExpr fontSizeSub inner
    let delimW := max (pxToSub 6) ((l.length + r.length) * (fontSizeSub / 2))
    (iw + delimW + pxToSub 6, ih + pxToSub 4)
  | .row items =>
    measureMathRow fontSizeSub items
where
  measureMathRow (fontSizeSub : SubPx) : List MathExpr → SubPx × SubPx
    | [] => (0, fontSizeSub)
    | m :: ms =>
      let (w1, h1) := measureMathExpr fontSizeSub m
      let (w2, h2) := measureMathRow fontSizeSub ms
      (w1 + w2 + (if ms.isEmpty then 0 else pxToSub 2), max h1 h2)

/-- Build a pure declarative `WidgetNode` tree for a KaTeX-style `MathExpr`
(`Fraction`, `Superscript`, `Subscript`, `Radical`, `Delimited`, `Row`). -/
def buildMathWidget (theme : Theme) (fontSizeSub : SubPx) : MathExpr → WidgetNode
  | .atom txt isItalic =>
    let (w, h) := measureMathExpr fontSizeSub (.atom txt isItalic)
    let st : TextStyle := {
      (Theme.bodyText theme) with
      sizeSub := fontSizeSub
      lineHeightSub := h
      italic := isItalic
      color := theme.palette.textPrimary
    }
    WidgetNode.text
      (BoxStyle.row 0 |>.withFixedSize w h)
      h
      [synthInlineRun st txt false false]
  | .operator op =>
    let (w, h) := measureMathExpr fontSizeSub (.operator op)
    let st : TextStyle := {
      (Theme.bodyText theme) with
      sizeSub := fontSizeSub
      lineHeightSub := h
      color := theme.palette.accent
    }
    WidgetNode.text
      (BoxStyle.row 0
        |>.withPadding (Edges.xy (pxToSub 4) 0)
        |>.withFixedSize w h)
      h
      [synthInlineRun st op false false]
  | .fraction numer denom =>
    let subFont := max (pxToSub 9) ((fontSizeSub * 3) / 4)
    let numerNode := buildMathWidget theme subFont numer
    let denomNode := buildMathWidget theme subFont denom
    let (fw, fh) := measureMathExpr fontSizeSub (.fraction numer denom)
    let barW := max (pxToSub 12) (fw - pxToSub 4)
    let vinculumBar : WidgetNode :=
      WidgetNode.rrect
        (BoxStyle.row 0 |>.withFixedSize barW (pxToSub 1))
        theme.palette.textPrimary
        CornerRadii.zero
    WidgetNode.box
      (BoxStyle.col (pxToSub 2)
        |>.withAlign .center
        |>.withPadding (Edges.xy (pxToSub 3) (pxToSub 1))
        |>.withFixedSize fw fh)
      [numerNode, vinculumBar, denomNode]
  | .superscript base sup =>
    let subFont := max (pxToSub 8) ((fontSizeSub * 2) / 3)
    let baseNode := buildMathWidget theme fontSizeSub base
    let supNode := buildMathWidget theme subFont sup
    let (w, h) := measureMathExpr fontSizeSub (.superscript base sup)
    WidgetNode.box
      (BoxStyle.row (pxToSub 1)
        |>.withAlign .start
        |>.withFixedSize w h)
      [baseNode, supNode]
  | .subscript base sub =>
    let subFont := max (pxToSub 8) ((fontSizeSub * 2) / 3)
    let baseNode := buildMathWidget theme fontSizeSub base
    let subNode := buildMathWidget theme subFont sub
    let (w, h) := measureMathExpr fontSizeSub (.subscript base sub)
    WidgetNode.box
      (BoxStyle.row (pxToSub 1)
        |>.withAlign .end_
        |>.withFixedSize w h)
      [baseNode, subNode]
  | .supSub base sup sub =>
    let subFont := max (pxToSub 8) ((fontSizeSub * 2) / 3)
    let baseNode := buildMathWidget theme fontSizeSub base
    let supNode := buildMathWidget theme subFont sup
    let subNode := buildMathWidget theme subFont sub
    let (_, supH) := measureMathExpr subFont sup
    let (supW, _) := measureMathExpr subFont sup
    let (subW, subH) := measureMathExpr subFont sub
    let stackW := max supW subW
    let stackNode :=
      WidgetNode.box
        (BoxStyle.col (pxToSub 1) |>.withFixedSize stackW (supH + subH + pxToSub 2))
        [supNode, subNode]
    let (w, h) := measureMathExpr fontSizeSub (.supSub base sup sub)
    WidgetNode.box
      (BoxStyle.row (pxToSub 1) |>.withAlign .center |>.withFixedSize w h)
      [baseNode, stackNode]
  | .radical radicand =>
    let radNode := buildMathWidget theme fontSizeSub radicand
    let (rw, rh) := measureMathExpr fontSizeSub radicand
    let (totalW, totalH) := measureMathExpr fontSizeSub (.radical radicand)
    let surdGlyphStyle : TextStyle := {
      (Theme.bodyText theme) with
      sizeSub := fontSizeSub
      lineHeightSub := totalH
      weight := 600
      color := theme.palette.accent
    }
    let surdCol : WidgetNode :=
      WidgetNode.text
        (BoxStyle.col 0 |>.withFixedSize (pxToSub 10) totalH)
        totalH
        [synthInlineRun surdGlyphStyle "√" false false]
    let overbar : WidgetNode :=
      WidgetNode.rrect
        (BoxStyle.row 0 |>.withFixedSize (rw + pxToSub 2) (pxToSub 1))
        theme.palette.textPrimary
        CornerRadii.zero
    let radicandCol : WidgetNode :=
      WidgetNode.box
        (BoxStyle.col (pxToSub 2) |>.withFixedSize (rw + pxToSub 2) (rh + pxToSub 4))
        [overbar, radNode]
    WidgetNode.box
      (BoxStyle.row 0 |>.withAlign .center |>.withFixedSize totalW totalH)
      [surdCol, radicandCol]
  | .delimited leftD rightD inner =>
    let innerNode := buildMathWidget theme fontSizeSub inner
    let (totalW, totalH) := measureMathExpr fontSizeSub (.delimited leftD rightD inner)
    let delimStyle : TextStyle := {
      (Theme.bodyText theme) with
      sizeSub := fontSizeSub + pxToSub 2
      lineHeightSub := totalH
      color := theme.palette.textSecondary
    }
    let leftNode :=
      WidgetNode.text
        (BoxStyle.row 0 |>.withFixedSize (pxToSub 8) totalH)
        totalH
        [synthInlineRun delimStyle leftD false false]
    let rightNode :=
      WidgetNode.text
        (BoxStyle.row 0 |>.withFixedSize (pxToSub 8) totalH)
        totalH
        [synthInlineRun delimStyle rightD false false]
    WidgetNode.box
      (BoxStyle.row (pxToSub 2) |>.withAlign .center |>.withFixedSize totalW totalH)
      [leftNode, innerNode, rightNode]
  | .row items =>
    let (w, h) := measureMathExpr fontSizeSub (.row items)
    let children := buildMathRowList theme fontSizeSub items
    WidgetNode.box
      (BoxStyle.row (pxToSub 2) |>.withAlign .center |>.withFixedSize w h)
      children
where
  buildMathRowList (theme : Theme) (fontSizeSub : SubPx) : List MathExpr → List WidgetNode
    | [] => []
    | m :: ms => buildMathWidget theme fontSizeSub m :: buildMathRowList theme fontSizeSub ms

/-- Flatten a `MathExpr` to a linear UTF-8 fallback representation when embedded inside an `InlineRun` stream. -/
def flattenMathExprToString : MathExpr → String
  | .atom txt _ => txt
  | .operator op => " " ++ op ++ " "
  | .fraction n d => "(" ++ flattenMathExprToString n ++ "/" ++ flattenMathExprToString d ++ ")"
  | .superscript b s => flattenMathExprToString b ++ "^" ++ flattenMathExprToString s
  | .subscript b s => flattenMathExprToString b ++ "_" ++ flattenMathExprToString s
  | .supSub b sup sub => flattenMathExprToString b ++ "_" ++ flattenMathExprToString sub ++ "^" ++ flattenMathExprToString sup
  | .radical r => "√(" ++ flattenMathExprToString r ++ ")"
  | .delimited l r i => l ++ flattenMathExprToString i ++ r
    | .row items => String.join (items.map flattenMathExprToString)

/-- FNV-1a 64-bit hash of a UTF-8 string (offset basis `14695981039346656037`, prime `1099511628211`). -/
def hashText64 (s : String) : UInt64 :=
  s.toList.foldl (fun h c => (h ^^^ c.toNat.toUInt64) * 1099511628211) 14695981039346656037

/-- SplitMix64 finalizer, used to mix `SpanKey` fields into one cache hash. -/
@[inline] def splitMix64 (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- Hash a `LeanUI.V2.SpanKey` (font, size, text hash) with SplitMix64. -/
def hashSpanKey (k : LeanUI.V2.SpanKey) : UInt64 :=
  splitMix64 (k.textHash ^^^ (k.font.toUInt64 <<< 32) ^^^ k.sizeSub.toUInt64)

/-- Memoized span layout: `SpanKey` → `(SpanAdvance, InlineRun)`, cap 512, with hit/miss counters. -/
structure RichSpanCache where
  store : LeanUI.V2.LruCache (LeanUI.V2.SpanKey × LeanUI.V2.SpanAdvance × InlineRun) :=
    { cap := 512 }
  hits : Nat := 0
  misses : Nat := 0
  deriving Inhabited

/-- Synthesize an `InlineRun` and its advance, returning a cache hit when the stored `SpanKey` matches. -/
def synthInlineRunCached (cache : RichSpanCache) (fontRoleId : Nat) (style : TextStyle) (text : String)
    (allowBreakAfter : Bool := true) (hardBreakAfter : Bool := false) :
    InlineRun × LeanUI.V2.SpanAdvance × RichSpanCache :=
  let key : LeanUI.V2.SpanKey := {
    font := fontRoleId
    sizeSub := style.sizeSub
    textHash := hashText64 text
  }
  match cache.store.lookup hashSpanKey key with
  | some entry =>
    if entry.1 == key then
      (entry.2.2, entry.2.1, { cache with store := cache.store.touch hashSpanKey key, hits := cache.hits + 1 })
    else
      let run := synthInlineRun style text allowBreakAfter hardBreakAfter
      let adv : LeanUI.V2.SpanAdvance := run.advance
      let store' := cache.store.insert hashSpanKey key (key, adv, run)
      (run, adv, { cache with store := store', misses := cache.misses + 1 })
  | none =>
    let run := synthInlineRun style text allowBreakAfter hardBreakAfter
    let adv : LeanUI.V2.SpanAdvance := run.advance
    let store' := cache.store.insert hashSpanKey key (key, adv, run)
    (run, adv, { cache with store := store', misses := cache.misses + 1 })

private def mathIsSpace : Char → Bool
  | ' ' | '\t' | '\n' | '\r' => true
  | _ => false

private def mathSkip : List Char → List Char
  | [] => []
  | c :: cs => if mathIsSpace c then mathSkip cs else c :: cs

private def mathOps : List Char := ['+', '-', '*', '/', '=', '<', '>']

private def packMath (acc : List MathExpr) (rest : List Char) : MathExpr × List Char :=
  match acc.reverse with
  | [] => (MathExpr.atom "" true, rest)
  | [m] => (m, rest)
  | ms => (MathExpr.row ms, rest)

private def liftSup (base sup : MathExpr) : MathExpr :=
  match base with
  | .subscript b sub => MathExpr.supSub b sup sub
  | other => MathExpr.superscript other sup

private def liftSub (base sub : MathExpr) : MathExpr :=
  match base with
  | .superscript b sup => MathExpr.supSub b sup sub
  | other => MathExpr.subscript other sub

private def mathGrab (fuel depth : Nat) (acc cs : List Char) : String × List Char :=
  match fuel with
  | 0 => (String.ofList acc.reverse, cs)
  | fuel + 1 =>
    match cs with
    | [] => (String.ofList acc.reverse, [])
    | '{' :: ys => mathGrab fuel (depth + 1) ('{' :: acc) ys
    | '}' :: ys =>
      if depth == 0 then (String.ofList acc.reverse, ys)
      else mathGrab fuel (depth - 1) ('}' :: acc) ys
    | c :: ys => mathGrab fuel depth (c :: acc) ys

private def mathBrace (fuel : Nat) (cs : List Char) : String × List Char :=
  match fuel with
  | 0 => ("", cs)
  | fuel + 1 =>
    match mathSkip cs with
    | '{' :: rest => mathGrab fuel 0 [] rest
    | _ => ("", cs)

private def mathCmd (fuel : Nat) (acc cs : List Char) : String × List Char :=
  match fuel with
  | 0 => (String.ofList ('\\' :: acc).reverse, cs)
  | fuel + 1 =>
    match cs with
    | [] => (String.ofList ('\\' :: acc).reverse, [])
    | c :: ys =>
      if c.isAlpha then mathCmd fuel (c :: acc) ys
      else (String.ofList ('\\' :: acc).reverse, c :: ys)

private def mathWord (fuel : Nat) (acc cs : List Char) : String × List Char :=
  match fuel with
  | 0 => (String.ofList acc.reverse, cs)
  | fuel + 1 =>
    match cs with
    | [] => (String.ofList acc.reverse, [])
    | d :: ys =>
      if d == '^' || d == '_' || d == '(' || d == ')' || d == '\\' || mathIsSpace d
          || mathOps.contains d then
        (String.ofList acc.reverse, d :: ys)
      else mathWord fuel (d :: acc) ys

private def mathAtom (fuel : Nat) (cs : List Char) : String × List Char :=
  match fuel with
  | 0 => ("", cs)
  | fuel + 1 =>
    match mathSkip cs with
    | '{' :: _ => mathBrace fuel cs
    | '\\' :: rest => mathCmd 32 [] rest
    | c :: rest =>
      if c == '^' || c == '_' || c == '(' || c == ')' then ("", c :: rest)
      else (String.ofList [c], rest)
    | [] => ("", [])

mutual
private def mathRow (fuel : Nat) (acc : List MathExpr) (cs : List Char) : MathExpr × List Char :=
  match fuel with
  | 0 => packMath acc cs
  | fuel + 1 =>
    match mathSkip cs with
    | [] => packMath acc []
    | ')' :: rest => packMath acc (')' :: rest)
    | '(' :: rest =>
      let (inner, after) := mathRow fuel [] rest
      let after' := match mathSkip after with
        | ')' :: more => more
        | other => other
      mathRow fuel (MathExpr.delimited "(" ")" inner :: acc) after'
    | '\\' :: 'f' :: 'r' :: 'a' :: 'c' :: rest =>
      let (ns, afterN) := mathBrace fuel rest
      let (ds, afterD) := mathBrace fuel afterN
      mathRow fuel (MathExpr.fraction (mathExpr fuel ns.toList) (mathExpr fuel ds.toList) :: acc) afterD
    | '\\' :: 's' :: 'q' :: 'r' :: 't' :: rest =>
      let (body, after) := mathBrace fuel rest
      let rad :=
        if body.isEmpty then
          match mathSkip rest with
          | '(' :: more =>
            let (inner, afterP) := mathRow fuel [] more
            let after' := match mathSkip afterP with
              | ')' :: tail => tail
              | other => other
            (inner, after')
          | _ => (MathExpr.atom "" true, rest)
        else
          (mathExpr fuel body.toList, after)
      mathRow fuel (MathExpr.radical rad.1 :: acc) rad.2
    | '^' :: rest =>
      let (supS, after) := mathAtom fuel rest
      let sup := if supS.isEmpty then MathExpr.atom "" true else mathExpr fuel supS.toList
      match acc with
      | [] => mathRow fuel [MathExpr.superscript (MathExpr.atom "" true) sup] after
      | base :: prev => mathRow fuel (liftSup base sup :: prev) after
    | '_' :: rest =>
      let (subS, after) := mathAtom fuel rest
      let sub := if subS.isEmpty then MathExpr.atom "" true else mathExpr fuel subS.toList
      match acc with
      | [] => mathRow fuel [MathExpr.subscript (MathExpr.atom "" true) sub] after
      | base :: prev => mathRow fuel (liftSub base sub :: prev) after
    | c :: rest =>
      if mathOps.contains c then
        mathRow fuel (MathExpr.operator (String.ofList [c]) :: acc) rest
      else
        let (w, after) := mathWord 64 [] (c :: rest)
        mathRow fuel (MathExpr.atom w true :: acc) after
private def mathExpr (fuel : Nat) (cs : List Char) : MathExpr :=
  match fuel with
  | 0 => MathExpr.atom (String.ofList cs) true
  | fuel + 1 => (mathRow fuel [] cs).1
end

/-- Total, fuel-bounded KaTeX-simple parser: `^` superscript, `_` subscript, `\frac{a}{b}`, `\sqrt{x}`, `( ... )`. -/
def parseMathSimple (src : String) : MathExpr :=
  mathExpr 256 src.toList

private def inlineUntil (stop : Char → Bool) (fuel : Nat) (acc : List Char) (cs : List Char) :
    List Char × List Char :=
  match fuel with
  | 0 => (acc.reverse, cs)
  | fuel + 1 =>
    match cs with
    | [] => (acc.reverse, [])
    | c :: rest =>
      if stop c then (acc.reverse, c :: rest)
      else inlineUntil stop fuel (c :: acc) rest

private def inlineSpan (fuel : Nat) (acc : List RichInline) (cs : List Char) : List RichInline :=
  match fuel with
  | 0 =>
    let rest := String.ofList cs
    (if rest.isEmpty then acc else RichInline.text rest :: acc).reverse
  | fuel + 1 =>
    match cs with
    | [] => acc.reverse
    | '`' :: rest =>
      let (buf, after) := inlineUntil (· == '`') fuel [] rest
      match after with
      | '`' :: more => inlineSpan fuel (RichInline.inlineCode (String.ofList buf) :: acc) more
      | _ => (RichInline.text ("`" ++ String.ofList buf) :: acc).reverse
    | '$' :: rest =>
      let (buf, after) := inlineUntil (· == '$') fuel [] rest
      match after with
      | '$' :: more =>
        inlineSpan fuel (RichInline.inlineMath (parseMathSimple (String.ofList buf)) :: acc) more
      | _ => (RichInline.text ("$" ++ String.ofList buf) :: acc).reverse
    | '*' :: '*' :: rest =>
      let (buf, after) := inlineUntil (· == '*') fuel [] rest
      match after with
      | '*' :: '*' :: more => inlineSpan fuel (RichInline.bold (String.ofList buf) :: acc) more
      | _ => (RichInline.text ("**" ++ String.ofList buf) :: acc).reverse
    | '*' :: rest =>
      let (buf, after) := inlineUntil (· == '*') fuel [] rest
      match after with
      | '*' :: more => inlineSpan fuel (RichInline.italic (String.ofList buf) :: acc) more
      | _ => (RichInline.text ("*" ++ String.ofList buf) :: acc).reverse
    | '[' :: rest =>
      let (lab, afterL) := inlineUntil (· == ']') fuel [] rest
      match afterL with
      | ']' :: '(' :: more =>
        let (url, afterU) := inlineUntil (· == ')') fuel [] more
        match afterU with
        | ')' :: tail =>
          inlineSpan fuel (RichInline.link (String.ofList lab) (String.ofList url) none :: acc) tail
        | _ => (RichInline.text ("[" ++ String.ofList lab ++ "](" ++ String.ofList url) :: acc).reverse
      | _ => (RichInline.text ("[" ++ String.ofList lab) :: acc).reverse
    | c :: rest =>
      let (buf, after) := inlineUntil (fun d => d == '`' || d == '$' || d == '*' || d == '[') fuel [c] rest
      inlineSpan fuel (RichInline.text (String.ofList buf) :: acc) after

/-- Total, fuel-bounded inline Markdown: `` `code` ``, `**bold**`, `*italic*`, `[label](url)`, `$math$`. -/
def parseInlineMarkdown (src : String) : List RichInline :=
  inlineSpan 4096 [] src.toList

private def mdTrim : List Char → List Char
  | [] => []
  | ' ' :: cs => mdTrim cs
  | '\t' :: cs => mdTrim cs
  | cs => cs

private def mdStarts : List Char → List Char → Bool
  | [], _ => true
  | _, [] => false
  | a :: ps, b :: ss => a == b && mdStarts ps ss

private def mdCodeLine (s : String) : List CodeToken :=
  [{ text := s, role := .plain }]

private def mdTakeFence (lang : String) (fuel : Nat) (buf rest : List String) :
    RichBlock × List String :=
  match fuel with
  | 0 => (RichBlock.codeBlock lang (buf.reverse.map mdCodeLine) none, rest)
  | fuel + 1 =>
    match rest with
    | [] => (RichBlock.codeBlock lang (buf.reverse.map mdCodeLine) none, [])
    | l :: more =>
      if mdTrim l.toList == ['`', '`', '`'] then
        (RichBlock.codeBlock lang (buf.reverse.map mdCodeLine) none, more)
      else
        mdTakeFence lang fuel (l :: buf) more

private def mdTakeDisplay (fuel : Nat) (buf rest : List String) : RichBlock × List String :=
  match fuel with
  | 0 => (RichBlock.mathBlock (parseMathSimple (String.intercalate "\n" buf.reverse)), rest)
  | fuel + 1 =>
    match rest with
    | [] => (RichBlock.mathBlock (parseMathSimple (String.intercalate "\n" buf.reverse)), [])
    | l :: more =>
      if mdStarts ['$', '$'] (mdTrim l.toList) then
        (RichBlock.mathBlock (parseMathSimple (String.intercalate "\n" buf.reverse)), more)
      else
        mdTakeDisplay fuel (l :: buf) more

private def mdBlocks (fuel : Nat) (acc : List RichBlock) (ls : List String) : List RichBlock :=
  match fuel with
  | 0 => acc.reverse
  | fuel + 1 =>
    match ls with
    | [] => acc.reverse
    | line :: rest =>
      let t := mdTrim line.toList
      if t == [] then
        mdBlocks fuel acc rest
      else if mdStarts ['$', '$'] t then
        let first := String.ofList (t.drop 2)
        if first.toList.length ≥ 2 && first.toList.reverse.take 2 == ['$', '$'] then
          let inner := String.ofList (first.toList.dropLast.dropLast)
          mdBlocks fuel (RichBlock.mathBlock (parseMathSimple inner) :: acc) rest
        else
          let seed := if first.isEmpty then [] else [first]
          let (blk, more) := mdTakeDisplay fuel seed rest
          mdBlocks fuel (blk :: acc) more
      else if mdStarts ['`', '`', '`'] t then
        let lang := String.ofList (mdTrim (t.drop 3))
        let (blk, more) := mdTakeFence lang fuel [] rest
        mdBlocks fuel (blk :: acc) more
      else if mdStarts ['#', '#', '#'] t then
        mdBlocks fuel (RichBlock.heading 3 (parseInlineMarkdown (String.ofList (mdTrim (t.drop 3)))) :: acc) rest
      else if mdStarts ['#', '#'] t then
        mdBlocks fuel (RichBlock.heading 2 (parseInlineMarkdown (String.ofList (mdTrim (t.drop 2)))) :: acc) rest
      else if mdStarts ['#'] t then
        mdBlocks fuel (RichBlock.heading 1 (parseInlineMarkdown (String.ofList (mdTrim (t.drop 1)))) :: acc) rest
      else if mdStarts ['>', ' '] t || t == ['>'] then
        let body := if t == ['>'] then "" else String.ofList (t.drop 2)
        mdBlocks fuel (RichBlock.blockQuote [RichBlock.paragraph (parseInlineMarkdown body)] :: acc) rest
      else if mdStarts ['-', ' '] t || mdStarts ['*', ' '] t then
        mdBlocks fuel (RichBlock.bulletList [parseInlineMarkdown (String.ofList (t.drop 2))] :: acc) rest
      else
        mdBlocks fuel (RichBlock.paragraph (parseInlineMarkdown line) :: acc) rest

/-- Total, fuel-bounded block Markdown: headings, quotes, lists, `$$` display math, fenced code, paragraphs. -/
def parseMarkdownBlocks (src : String) : List RichBlock :=
  mdBlocks 512 [] (src.splitOn "\n")

/-- KaTeX math box: baseline-aligned scripts, spaced operators, fraction bar `max (pxToSub 1)`, radical vinculum. -/
def buildMathBox (theme : Theme) (fontSizeSub : SubPx) : MathExpr → WidgetNode
  | .atom txt isItalic => buildMathWidget theme fontSizeSub (.atom txt isItalic)
  | .operator op =>
    let (w, h) := measureMathExpr fontSizeSub (.operator op)
    let gap := pxToSub 4
    let st : TextStyle := {
      (Theme.bodyText theme) with
      sizeSub := fontSizeSub
      lineHeightSub := h
      color := theme.palette.accent
    }
    WidgetNode.text
      (BoxStyle.row 0
        |>.withPadding (Edges.xy gap 0)
        |>.withFixedSize (w + gap) h)
      h
      [synthInlineRun st (" " ++ op ++ " ") false false]
  | .fraction numer denom =>
    let subFont := max (pxToSub 9) ((fontSizeSub * 3) / 4)
    let numerNode := buildMathBox theme subFont numer
    let denomNode := buildMathBox theme subFont denom
    let (fw, fh) := measureMathExpr fontSizeSub (.fraction numer denom)
    let barW := max (pxToSub 12) (fw - pxToSub 4)
    let barT := max (pxToSub 1) (fontSizeSub / 24)
    let vinculumBar : WidgetNode :=
      WidgetNode.rrect
        (BoxStyle.row 0 |>.withFixedSize barW barT)
        theme.palette.textPrimary
        CornerRadii.zero
    WidgetNode.box
      (BoxStyle.col (pxToSub 2)
        |>.withAlign .center
        |>.withPadding (Edges.xy (pxToSub 3) (pxToSub 1))
        |>.withFixedSize fw (fh + barT))
      [numerNode, vinculumBar, denomNode]
  | .superscript base sup =>
    let subFont := max (pxToSub 8) ((fontSizeSub * 2) / 3)
    let baseNode := buildMathBox theme fontSizeSub base
    let supNode := buildMathBox theme subFont sup
    let (w, h) := measureMathExpr fontSizeSub (.superscript base sup)
    let rise := max (pxToSub 1) (fontSizeSub / 3)
    WidgetNode.box
      (BoxStyle.row (pxToSub 1) |>.withAlign .start |>.withFixedSize w (h + rise))
      [baseNode,
        WidgetNode.box
          (BoxStyle.col 0 |>.withPadding (Edges.trbl 0 0 rise 0))
          [supNode]]
  | .subscript base sub =>
    let subFont := max (pxToSub 8) ((fontSizeSub * 2) / 3)
    let baseNode := buildMathBox theme fontSizeSub base
    let subNode := buildMathBox theme subFont sub
    let (w, h) := measureMathExpr fontSizeSub (.subscript base sub)
    let drop := max (pxToSub 1) (fontSizeSub / 4)
    WidgetNode.box
      (BoxStyle.row (pxToSub 1) |>.withAlign .end_ |>.withFixedSize w (h + drop))
      [baseNode,
        WidgetNode.box
          (BoxStyle.col 0 |>.withPadding (Edges.trbl drop 0 0 0))
          [subNode]]
  | .supSub base sup sub => buildMathWidget theme fontSizeSub (.supSub base sup sub)
  | .radical radicand =>
    let radNode := buildMathBox theme fontSizeSub radicand
    let (rw, rh) := measureMathExpr fontSizeSub radicand
    let (totalW, totalH) := measureMathExpr fontSizeSub (.radical radicand)
    let barT := max (pxToSub 1) (fontSizeSub / 24)
    let surdGlyphStyle : TextStyle := {
      (Theme.bodyText theme) with
      sizeSub := fontSizeSub
      lineHeightSub := totalH
      weight := 600
      color := theme.palette.accent
    }
    let surdCol : WidgetNode :=
      WidgetNode.text
        (BoxStyle.col 0 |>.withFixedSize (pxToSub 10) totalH)
        totalH
        [synthInlineRun surdGlyphStyle "√" false false]
    let vinculum : WidgetNode :=
      WidgetNode.rrect
        (BoxStyle.row 0 |>.withFixedSize (rw + pxToSub 2) barT)
        theme.palette.textPrimary
        CornerRadii.zero
    let radicandCol : WidgetNode :=
      WidgetNode.box
        (BoxStyle.col (pxToSub 2) |>.withFixedSize (rw + pxToSub 2) (rh + pxToSub 4 + barT))
        [vinculum, radNode]
    WidgetNode.box
      (BoxStyle.row 0 |>.withAlign .center |>.withFixedSize totalW (totalH + barT))
      [surdCol, radicandCol]
  | .delimited leftD rightD inner => buildMathWidget theme fontSizeSub (.delimited leftD rightD inner)
  | .row items =>
    let (w, h) := measureMathExpr fontSizeSub (.row items)
    WidgetNode.box
      (BoxStyle.row (pxToSub 2) |>.withAlign .center |>.withFixedSize w h)
      (items.map (buildMathBox theme fontSizeSub))

/-- Convert a list of `RichInline` spans into `InlineRun`s for word-wrapped paragraph/heading rendering. -/
def richInlinesToRuns (theme : Theme) (baseStyle : TextStyle) (inlines : List RichInline) : List InlineRun :=
  inlines.map fun inl =>
    match inl with
    | .text txt => synthInlineRun baseStyle txt
    | .bold txt => synthInlineRun { baseStyle with weight := 700 } txt
    | .italic txt => synthInlineRun { baseStyle with italic := true } txt
    | .inlineCode code =>
      synthInlineRun
        { (Theme.codeText theme) with color := theme.palette.accent }
        ("`" ++ code ++ "`")
    | .link label _ _ =>
      synthInlineRun
        { baseStyle with color := theme.palette.accent, underline := true }
        label
    | .inlineMath expr =>
      synthInlineRun
        { baseStyle with italic := true, color := theme.palette.diffHunkText }
        (flattenMathExprToString expr)

/-- Build a syntax-highlighted `CodeBlock` widget with language header bar and focusable copy button (`WidgetId`). -/
def buildCodeBlockWidget (theme : Theme) (availW : SubPx) (language : String)
    (lines : List (List CodeToken)) (copyButtonId : Option WidgetId := none) : WidgetNode :=
  let pal := theme.palette
  let headerH : SubPx := pxToSub 32
  let lineH : SubPx := theme.typo.lineBase
  let lineCount := max 1 lines.length
  let bodyH : SubPx := lineCount * lineH + pxToSub 16
  let totalH : SubPx := headerH + bodyH
  let langStyle := Theme.mutedText theme
  let langLabel : WidgetNode :=
    WidgetNode.text
      (BoxStyle.row 0 |>.withFixedSize (availW - pxToSub 110) (pxToSub 18))
      theme.typo.lineTight
      [synthInlineRun langStyle (if language.isEmpty then "text" else language)]
  let copyBtnRaw : WidgetNode :=
    WidgetNode.rrect
      (BoxStyle.row (pxToSub 4)
        |>.withAlign .center
        |>.withPadding (Edges.xy (pxToSub 8) (pxToSub 4))
        |>.withFixedSize (pxToSub 64) (pxToSub 22))
      pal.surface
      (CornerRadii.uniform theme.radiusSm)
      (BorderStyle.uniform theme.borderWidth pal.border)
      [WidgetNode.text
        (BoxStyle.row 0 |>.withFixedSize (pxToSub 48) (pxToSub 14))
        theme.typo.lineTight
        [synthInlineRun langStyle "Copy"]]
      copyButtonId
  let copyBtn : WidgetNode :=
    match copyButtonId with
    | some wid => WidgetNode.focusable wid copyBtnRaw
    | none => copyBtnRaw
  let headerBar : WidgetNode :=
    WidgetNode.rrect
      (BoxStyle.row (pxToSub 8)
        |>.withAlign .center
        |>.withJustify .spaceBetween
        |>.withPadding (Edges.xy (pxToSub 12) (pxToSub 5))
        |>.withFixedSize availW headerH)
      pal.elevatedSurface
      { topLeft := theme.radiusMd, topRight := theme.radiusMd, bottomRight := 0, bottomLeft := 0 }
      { widths := Edges.trbl 0 0 theme.borderWidth 0, color := pal.borderSubtle }
      [langLabel, copyBtn]
  let lineNodes : List WidgetNode :=
    lines.map fun tokLine =>
      let runs := codeTokensToRuns theme tokLine
      WidgetNode.text
        (BoxStyle.row 0 |>.withFixedSize (availW - pxToSub 24) lineH)
        lineH
        runs
  let codeBody : WidgetNode :=
    WidgetNode.box
      (BoxStyle.col 0
        |>.withPadding (Edges.xy (pxToSub 12) (pxToSub 8))
        |>.withFixedSize availW bodyH
        |>.withBg pal.codeBg)
      lineNodes
  WidgetNode.rrect
    (BoxStyle.col 0 |>.withFixedSize availW totalH)
    pal.codeBg
    (CornerRadii.uniform theme.radiusMd)
    (BorderStyle.uniform theme.borderWidth pal.borderSubtle)
    [headerBar, codeBody]

/-- Build a declarative `WidgetNode` for a single `RichBlock`. -/
def buildRichBlockWidget (theme : Theme) (availW : SubPx) : RichBlock → WidgetNode
  | .paragraph inlines =>
    let baseStyle := Theme.bodyText theme
    let runs := richInlinesToRuns theme baseStyle inlines
    let (_, _, wrappedH) := wrapInlineRuns availW baseStyle.lineHeightSub runs
    let h := max baseStyle.lineHeightSub wrappedH
    -- If paragraph contains any `inlineMath` spans, also render their structured KaTeX boxes in a companion row
    let mathBoxes : List WidgetNode :=
      inlines.filterMap fun inl =>
        match inl with
        | .inlineMath expr => some (buildMathWidget theme theme.typo.base expr)
        | _ => none
    let textNode :=
      WidgetNode.text
        (BoxStyle.row 0 |>.withFixedSize availW h)
        baseStyle.lineHeightSub
        runs
    if mathBoxes.isEmpty then
      textNode
    else
      WidgetNode.box
        (BoxStyle.col (pxToSub 6) |>.withFixedSize availW (h + pxToSub 28))
        (textNode ::
          [WidgetNode.box (BoxStyle.row (pxToSub 8) |>.withAlign .center |>.withFixedSize availW (pxToSub 22)) mathBoxes])
  | .heading level inlines =>
    let hSize :=
      if level <= 1 then theme.typo.xl
      else if level == 2 then theme.typo.lg
      else theme.typo.md
    let lh := if level <= 2 then theme.typo.lineHeading else theme.typo.lineRelaxed
    let hStyle : TextStyle := {
      (Theme.headingText theme) with
      sizeSub := hSize
      lineHeightSub := lh
      weight := 700
    }
    let runs := richInlinesToRuns theme hStyle inlines
    WidgetNode.text
      (BoxStyle.row 0 |>.withFixedSize availW lh)
      lh
      runs
  | .codeBlock language lines copyButtonId =>
    buildCodeBlockWidget theme availW language lines copyButtonId
  | .blockQuote innerBlocks =>
    let innerW := availW - pxToSub 20
    let children := buildRichBlockList theme innerW innerBlocks
    let totalH := pxToSub (max 36 (innerBlocks.length * 28))
    WidgetNode.rrect
      (BoxStyle.col (pxToSub 6)
        |>.withPadding (Edges.trbl (pxToSub 6) (pxToSub 10) (pxToSub 6) (pxToSub 14))
        |>.withFixedSize availW totalH)
      theme.palette.elevatedSurface
      (CornerRadii.uniform theme.radiusSm)
      { widths := Edges.trbl 0 0 0 (pxToSub 3), color := theme.palette.accent }
      children
  | .bulletList items =>
    let baseStyle := Theme.bodyText theme
    let itemH := baseStyle.lineHeightSub
    let rows : List WidgetNode :=
      items.map fun itemInlines =>
        let dot : WidgetNode :=
          WidgetNode.rrect
            (BoxStyle.row 0 |>.withFixedSize (pxToSub 6) (pxToSub 6))
            theme.palette.accent
            (CornerRadii.uniform (pxToSub 3))
        let runs := richInlinesToRuns theme baseStyle itemInlines
        let txt : WidgetNode :=
          WidgetNode.text
            (BoxStyle.row 0 |>.withFixedSize (availW - pxToSub 20) itemH)
            itemH
            runs
        WidgetNode.box
          (BoxStyle.row (pxToSub 8) |>.withAlign .center |>.withFixedSize availW itemH)
          [dot, txt]
    let totalH := max itemH (items.length * (itemH + pxToSub 4))
    WidgetNode.box
      (BoxStyle.col (pxToSub 4) |>.withFixedSize availW totalH)
      rows
  | .mathBlock expr =>
    let mathNode := buildMathWidget theme theme.typo.md expr
    let (_, mh) := measureMathExpr theme.typo.md expr
    let boxH := mh + pxToSub 16
    WidgetNode.rrect
      (BoxStyle.row 0
        |>.withAlign .center
        |>.withJustify .center
        |>.withPadding (Edges.all (pxToSub 8))
        |>.withFixedSize availW boxH)
      theme.palette.elevatedSurface
      (CornerRadii.uniform theme.radiusSm)
      (BorderStyle.uniform theme.borderWidth theme.palette.borderSubtle)
      [mathNode]
where
  buildRichBlockList (theme : Theme) (availW : SubPx) : List RichBlock → List WidgetNode
    | [] => []
    | b :: bs => buildRichBlockWidget theme availW b :: buildRichBlockList theme availW bs

/-- Build a vertical document container from a list of `RichBlock`s. -/
def buildRichDocumentWidget (theme : Theme) (availW : SubPx) (blocks : List RichBlock) : WidgetNode :=
  let children := buildRichBlockWidget.buildRichBlockList theme availW blocks
  WidgetNode.box
    (BoxStyle.col (pxToSub 10) |>.withFixedSize availW (pxToSub (max 48 (blocks.length * 56))))
    children

/-- Build a document with memoized span layout, threading `RichSpanCache` through every inline span. -/
def buildRichDocumentMemoized (cache : RichSpanCache) (theme : Theme) (availW : SubPx)
    (blocks : List RichBlock) : WidgetNode × RichSpanCache :=
  let (children, cache') := foldBlocks theme availW cache blocks
  (WidgetNode.box
      (BoxStyle.col (pxToSub 10) |>.withFixedSize availW (pxToSub (max 48 (blocks.length * 56))))
      children,
    cache')
where
  pushRun (fontRoleId : Nat) (style : TextStyle) (text : String) (allow hard : Bool)
      : List InlineRun × RichSpanCache → List InlineRun × RichSpanCache
    | (runs, c) =>
      let (run, _, c') := synthInlineRunCached c fontRoleId style text allow hard
      (runs ++ [run], c')
  inlinesCached (theme : Theme) (baseStyle : TextStyle) (inlines : List RichInline) (c0 : RichSpanCache) :
      List InlineRun × RichSpanCache :=
    inlines.foldl (fun (acc : List InlineRun × RichSpanCache) inl =>
      match inl with
      | .text txt => pushRun baseStyle.fontId baseStyle txt true false acc
      | .bold txt => pushRun baseStyle.fontId { baseStyle with weight := 700 } txt true false acc
      | .italic txt => pushRun baseStyle.fontId { baseStyle with italic := true } txt true false acc
      | .inlineCode code =>
        pushRun (baseStyle.fontId + 1) { (Theme.codeText theme) with color := theme.palette.accent }
          ("`" ++ code ++ "`") false false acc
      | .link label _ _ =>
        pushRun (baseStyle.fontId + 2) { baseStyle with color := theme.palette.accent, underline := true }
          label true false acc
      | .inlineMath expr =>
        pushRun (baseStyle.fontId + 3) { baseStyle with italic := true, color := theme.palette.diffHunkText }
          (flattenMathExprToString expr) true false acc
    ) ([], c0)
  buildMathBoxCached (c : RichSpanCache) (theme : Theme) (fontSizeSub : SubPx) (expr : MathExpr) :
      WidgetNode × RichSpanCache :=
    let node := buildMathBox theme fontSizeSub expr
    let label := flattenMathExprToString expr
    let style : TextStyle := { (Theme.bodyText theme) with sizeSub := fontSizeSub, italic := true }
    let (_, _, c') := synthInlineRunCached c style.fontId style label false false
    (node, c')
  oneBlock (theme : Theme) (w : SubPx) (c : RichSpanCache) : RichBlock → WidgetNode × RichSpanCache
    | .paragraph inlines =>
      let baseStyle := Theme.bodyText theme
      let (runs, c1) := inlinesCached theme baseStyle inlines c
      let (_, _, wrappedH) := wrapInlineRuns w baseStyle.lineHeightSub runs
      let h := max baseStyle.lineHeightSub wrappedH
      let (mathBoxes, c2) := inlines.foldl (fun (acc : List WidgetNode × RichSpanCache) inl =>
        match inl with
        | .inlineMath expr =>
          let (node, c') := buildMathBoxCached acc.2 theme theme.typo.base expr
          (acc.1 ++ [node], c')
        | _ => acc) ([], c1)
      let textNode :=
        WidgetNode.text (BoxStyle.row 0 |>.withFixedSize w h) baseStyle.lineHeightSub runs
      if mathBoxes.isEmpty then
        (textNode, c2)
      else
        (WidgetNode.box
          (BoxStyle.col (pxToSub 6) |>.withFixedSize w (h + pxToSub 28))
          (textNode ::
            [WidgetNode.box (BoxStyle.row (pxToSub 8) |>.withAlign .center |>.withFixedSize w (pxToSub 22)) mathBoxes]),
         c2)
    | .heading level inlines =>
      let hSize :=
        if level <= 1 then theme.typo.xl
        else if level == 2 then theme.typo.lg
        else theme.typo.md
      let lh := if level <= 2 then theme.typo.lineHeading else theme.typo.lineRelaxed
      let hStyle : TextStyle := {
        (Theme.headingText theme) with
        sizeSub := hSize
        lineHeightSub := lh
        weight := 700
      }
      let (runs, c1) := inlinesCached theme hStyle inlines c
      (WidgetNode.text (BoxStyle.row 0 |>.withFixedSize w lh) lh runs, c1)
    | .codeBlock language lines copyButtonId =>
      (buildCodeBlockWidget theme w language lines copyButtonId, c)
    | .blockQuote innerBlocks =>
      let innerW := w - pxToSub 20
      let (children, c1) := foldBlocks theme innerW c innerBlocks
      let totalH := pxToSub (max 36 (innerBlocks.length * 28))
      (WidgetNode.rrect
        (BoxStyle.col (pxToSub 6)
          |>.withPadding (Edges.trbl (pxToSub 6) (pxToSub 10) (pxToSub 6) (pxToSub 14))
          |>.withFixedSize w totalH)
        theme.palette.elevatedSurface
        (CornerRadii.uniform theme.radiusSm)
        { widths := Edges.trbl 0 0 0 (pxToSub 3), color := theme.palette.accent }
        children, c1)
    | .bulletList items =>
      let baseStyle := Theme.bodyText theme
      let itemH := baseStyle.lineHeightSub
      let (rows, c1) := items.foldl (fun (acc : List WidgetNode × RichSpanCache) itemInlines =>
        let dot : WidgetNode :=
          WidgetNode.rrect
            (BoxStyle.row 0 |>.withFixedSize (pxToSub 6) (pxToSub 6))
            theme.palette.accent
            (CornerRadii.uniform (pxToSub 3))
        let (runs, c') := inlinesCached theme baseStyle itemInlines acc.2
        let txt : WidgetNode :=
          WidgetNode.text
            (BoxStyle.row 0 |>.withFixedSize (w - pxToSub 20) itemH)
            itemH
            runs
        let row :=
          WidgetNode.box
            (BoxStyle.row (pxToSub 8) |>.withAlign .center |>.withFixedSize w itemH)
            [dot, txt]
        (acc.1 ++ [row], c')) ([], c)
      let totalH := max itemH (items.length * (itemH + pxToSub 4))
      (WidgetNode.box (BoxStyle.col (pxToSub 4) |>.withFixedSize w totalH) rows, c1)
    | .mathBlock expr =>
      let (mathNode, c1) := buildMathBoxCached c theme theme.typo.md expr
      let (_, mh) := measureMathExpr theme.typo.md expr
      let boxH := mh + pxToSub 16
      (WidgetNode.rrect
        (BoxStyle.row 0
          |>.withAlign .center
          |>.withJustify .center
          |>.withPadding (Edges.all (pxToSub 8))
          |>.withFixedSize w boxH)
        theme.palette.elevatedSurface
        (CornerRadii.uniform theme.radiusSm)
        (BorderStyle.uniform theme.borderWidth theme.palette.borderSubtle)
        [mathNode], c1)
  foldBlocks (theme : Theme) (w : SubPx) (c : RichSpanCache) :
      List RichBlock → List WidgetNode × RichSpanCache
    | [] => ([], c)
    | b :: bs =>
      let (node, c1) := oneBlock theme w c b
      let (rest, c2) := foldBlocks theme w c1 bs
      (node :: rest, c2)

end LeanUI.Widgets
