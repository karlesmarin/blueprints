/* Claude Opus 5.5, agente de blueprint. Ducci III: port del constructor y del estilo de GHU X (Codex GPT-6). Sin publicación ni certificación integral. */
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
