// Apply an explicit preference before the first paint.
try {
  const theme = localStorage.getItem("regscript.theme");
  if (theme === "dark" || theme === "light") document.documentElement.style.colorScheme = theme;
} catch (error) {
  if (error.name !== "SecurityError") throw error;
}
