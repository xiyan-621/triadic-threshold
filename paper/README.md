# Manuscripts

| Paper | English | 中文 |
| --- | --- | --- |
| I · Threshold | [PDF](threshold.pdf) · [Typst](main.typ) | [PDF](threshold-zh.pdf) · [Typst](zh.typ) |
| II · Window | [PDF](window.pdf) · [Typst](window.typ) | [PDF](window-zh.pdf) · [Typst](window-zh.typ) |

Run from the repository root. The PDFs were built with Typst 0.15.1, Libertinus Serif and Noto Serif SC for Chinese.

```sh
typst compile --root . paper/main.typ paper/threshold.pdf
typst compile --root . paper/zh.typ paper/threshold-zh.pdf
typst compile --root . paper/window.typ paper/window.pdf
typst compile --root . paper/window-zh.typ paper/window-zh.pdf
```

Both versions of Paper II use [figures.typ](figures.typ). Its second figure reads the [finite table](../checks/finite.csv). Keep the repository root accessible to Typst. The [proof guide](../Triadic/README.md) links the arguments to Lean.
