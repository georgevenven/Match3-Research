// Typeset with Typst 0.15.2. Page size in points. All figures are vector diagrams.
#let ink = rgb("#142d43")
#let txt = rgb("#1c3042")
#let muted = rgb("#50687b")
#let sea = rgb("#006b64")
#let light = rgb("#eef6f5")
#let stroke1 = rgb("#b5cfce")
#let orange = rgb("#a04420")
#let sand = rgb("#fff3e9")
#let sans = "Lato"
#let mono = "DejaVu Sans Mono"
#let serif = ("Libertinus Serif", "New Computer Modern")
#let book(part, head, title, body) = {
  set document(title: title, author: "Additive matching research notes", date: none)
  set page(width: 595pt, height: 820pt, margin: (x: 53pt, top: 67pt, bottom: 61pt),
    header-ascent: 16pt, footer-descent: 16pt,
    header: context {
      set text(font: sans, weight: 700, size: 8.6pt, tracking: .6pt)
      text(fill: sea)[ADDITIVE MATCHING  /  #part]
      h(1fr)
      text(fill: muted, weight: 600, tracking: .25pt)[#upper(head)]
      v(6pt)
      line(length: 100%, stroke: .75pt+stroke1)
    },
    footer: context {
      line(length:100%, stroke: .55pt+stroke1)
      v(4pt)
      set text(font: sans, size: 8.8pt, fill: muted)
      [Research manuscript   #h(4pt) / #h(4pt) December 2026]
      h(1fr)
      text(weight: 700, fill: ink)[#counter(page).display("01") #h(4pt) / #h(4pt) #counter(page).final().first()]
    })
  set text(font: serif, size: 12.15pt, fill: txt, lang: "en", hyphenate: false, ligatures: true)
  set par(justify: false, leading: .65em, spacing: .98em, first-line-indent: 0pt)
  set heading(numbering: none)
  show heading.where(level: 1): it => block(above: 0pt, below: 12pt, [
    #set text(font: sans, fill: ink, weight: 900, size: 24pt)
    #set par(leading: .20em)
    #it.body])
  show heading.where(level: 2): it => block(above: 15pt, below: 8pt, [
    #set text(font: sans, fill: sea, weight: 800, size: 13.7pt)
    #set par(leading: .2em)
    #it.body])
  show raw: set text(font: mono, size: .89em, fill: sea)
  show link: it => text(fill: sea, weight: 600, it)
  show math.equation.where(block: true): set block(above: .82em, below: .86em)
  show math.equation: set text(font: "New Computer Modern Math", fill: ink, size: 1.0em)
  set list(indent: .4em, body-indent: .5em, marker: text(fill: sea)[•], spacing: .43em)
  set enum(indent: .45em, body-indent: .6em, spacing: .45em)
  body
}
#let tag(t) = block(below:7pt,above:0pt,text(font:sans,weight:800,size:9pt,fill:sea,tracking:.85pt,upper(t)))
#let hero(t) = block(below:12pt,above:0pt)[
  #set par(leading: .48em)
  #text(font:sans,weight:900,size:30.5pt,fill:ink,t)]
#let lead(b) = block(above:5pt,below:13pt)[
  #set par(leading: .56em)
  #text(font: sans, size: 12.4pt, weight: 500, fill: muted, b)]
#let note(label,body, caution:false) = {
  block(fill: if caution {sand} else {light},inset:(x:13pt,y:10pt), stroke:(left: 2.25pt + if caution {orange} else {sea}), width:100%, above:10pt,below:10pt,breakable:false)[
    #set par(leading:.60em,spacing:.75em)
    #text(font:sans,size:10.3pt,weight:800,fill:if caution {orange} else {sea},label)#h(6pt)#body
  ]
}
#let checked(body) = {
  block(width:100%,above:12pt,below:1pt,inset:(top:6pt),stroke:(top:.45pt+stroke1),breakable:false)[
    #set text(font:sans,size:9.85pt,fill:muted)
    #set par(leading: .5em)
    #text(fill:sea,weight:800,tracking:.5pt,size:8.3pt)[LEAN] #h(4pt)#body]
}
#let gridtable(widths, ..cells) = {
  let n=widths.len()
  block(above:10pt,below:11pt,breakable:false)[
    #set text(font:sans, size:10.7pt)
    #set par(leading:.57em)
    #show table.cell.where(y:0): set text(weight:800, fill:ink)
    #table(columns:widths, stroke:(x:none,top:none,bottom:.45pt+stroke1),inset:(x:7pt,y:7pt),
      fill:(x,y)=> if y==0 {rgb("#dfeeed")} else if calc.rem(y,2)==0 {rgb("#f5f8f9")},
      align: left+horizon,..cells.pos())]
}
#let flow(..items) = block(width:100%,above:10pt,below:10pt,breakable:false)[
  #let n=items.pos().len()
  #let cols = range(2 * n - 1).map(i=>if calc.even(i){1fr}else{16pt})
  #let contents = ()
  #for (i,e) in items.pos().enumerate() {
    if i>0 { contents.push(text(size:13pt,fill:sea,[$arrow.r$])) }
    contents.push(block(inset:(x:3pt,y:8pt),fill: if calc.even(i){light}else{rgb("#eaf0f6")},width:100%)[
      #set par(leading:.43em)
      #align(center)[#text(font:sans,size:9.4pt,weight:800,fill:sea,e.at(0)) \
      #v(1pt)#text(font:sans,size:10.6pt,weight:600,fill:ink,e.at(1))]
    ])
  }
  #grid(columns:cols,align:center+horizon,..contents)]
#let caption(b)=block(above:4pt,below:9pt)[#set par(leading:.43em)
  #text(font:sans,size:9.55pt,fill:muted,b)]
#let entry(number, name, page)=block(above:3pt,below:4pt)[
  #set text(font:sans,size:10.8pt)
  #text(fill:sea,weight:800,number)#h(9pt)#text(weight:600,name)#box(width:1fr, inset:(x:6pt))[#repeat([#text(fill:stroke1)[. ]]) ]#text(fill:sea,weight:800,page)]
#let sht= "https://arxiv.org/pdf/2306.02896"
#let clv= "https://drops.dagstuhl.de/storage/00lipics/lipics-vol137-ccc2019/LIPIcs.CCC.2019.14/LIPIcs.CCC.2019.14.pdf"
#let qop=math.op("q")
#let ci = math.upright("i")
#let ce = math.upright("e")
#let Neq = math.op("Match")
#let prob = math.op("Pr")
#let quo = math.op("mod")
#let clip = math.op("floor")
#let modp = math.op("mod")
#let ord = math.op("ord")
#let sub = math.op("sub")

