/* © 2026 Carles Marín. A completely local TeX-to-SVG configuration. */
window.MathJax = {
  startup: {typeset: false},
  tex: {
    packages: {"[-]": ["autoload", "require"]},
    macros: {
      clave: ["\\boxed{#1}", 1],
      su: ["SU(#1)", 1],
      tr: "\\operatorname{tr}"
    }
  },
  svg: {fontCache: "local"},
  options: {enableMenu: false, skipHtmlTags: ["script","noscript","style","textarea","pre","code","svg"]}
};
