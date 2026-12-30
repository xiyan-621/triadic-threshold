// Shared vector drawings. The interval panel reads the verified CSV directly.
#let frame-example(caption) = block(inset:(x:8pt,y:6pt),stroke:0.45pt+rgb("bfd0ce"),radius:2pt)[
  #grid(columns:(168pt,1fr),column-gutter:12pt,align:horizon,
    box(width:168pt,height:85pt)[
      #let v = (83pt,16pt)
      #let a = (10pt,65pt)
      #let b = (52pt,65pt)
      #let x = (112pt,65pt)
      #let y = (154pt,65pt)
      #let ink = rgb("174548")
      #let warm = rgb("ac511d")
      #for w in (a,b) {place(top+left,line(start:v,end:w,stroke:1.25pt+ink))}
      #for w in (x,y) {place(top+left,line(start:v,end:w,stroke:(paint:warm,thickness:1.25pt,dash:"dashed")))}
      #place(top+left,line(start:x,end:y,stroke:2.3pt+ink))
      #for (p,l) in ((v,[$v$]),(a,[$p_1$]),(b,[$p_2$]),(x,[$x$]),(y,[$y$])) {
        place(top+left,dx:p.at(0)-2.6pt,dy:p.at(1)-2.6pt,circle(radius:2.6pt,fill:ink))
        place(top+left,dx:p.at(0)-8pt,dy:p.at(1)+if p==v {-15pt} else {5pt},
          box(width:16pt,align(center,text(size:10pt,l))))
      }
    ],
    text(size:10pt,caption)
  )
]

#let bands(caption) = block(breakable:false, inset:(x:10pt,y:7pt),stroke:0.4pt+rgb("bfd0ce"),radius:2pt)[
  #set text(size:9pt)
  #let rows = csv("../checks/finite.csv",row-type:dictionary)
  #let ink = rgb("15484c")
  #let warm = rgb("a94818")
  #let green = rgb("519994")
  #let at(a) = 32pt+a*351pt
  #align(center,box(width:395pt,height:108pt)[
    #for j in range(6) {
      let x = at(j/5)
      place(top+left,line(start:(x,0pt),end:(x,88pt),stroke:0.4pt+rgb("ccd9d6")))
      place(top+left,dx:x - 11pt,dy:92pt,box(width:22pt,align(center,[#(j/5)])))
    }
    #for (i,r) in rows.enumerate() {
      let y = 7pt+14.5pt*i
      let med = at(float(r.p50))
      let critical = at(0.336469565938167/calc.sqrt(int(r.n_total)))
      place(top+left,dx:0pt,dy:y - 4pt,[$n=#r.n_total$])
      place(top+left,line(start:(at(float(r.p10)),y),end:(at(float(r.p90)),y),stroke:2pt+green))
      place(top+left,dx:med - 2.6pt,dy:y - 2.6pt,circle(radius:2.6pt,fill:ink))
      place(top+left,line(start:(critical,y - 4pt),end:(critical,y+4pt),stroke:1.7pt+warm))
    }
    #place(top+left,dx:10pt,dy:92pt,[$p$])
  ])
  #caption
]
