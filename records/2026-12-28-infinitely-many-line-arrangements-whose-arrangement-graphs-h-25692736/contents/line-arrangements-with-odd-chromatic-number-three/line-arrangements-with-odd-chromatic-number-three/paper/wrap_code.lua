-- Pandoc Lua filter: insert clean LaTeX \allowbreak points inside inline code spans
-- so long paths, Lean identifiers, and commit SHAs wrap cleanly without Overfull \hbox.
local function escape_latex(s)
  local map = {
    ["\\"] = "\\textbackslash{}",
    ["{"]  = "\\{",
    ["}"]  = "\\}",
    ["$"]  = "\\$",
    ["&"]  = "\\&",
    ["#"]  = "\\#",
    ["%"]  = "\\%",
    ["_"]  = "\\_",
    ["^"]  = "\\textasciicircum{}",
    ["~"]  = "\\textasciitilde{}",
  }
  return (s:gsub("[\\{}$&#%%_^~]", map))
end

function Code(el)
  if FORMAT ~= "latex" then
    return nil
  end
  local s = el.text
  local out = {}
  local run = 0
  local hexrun = 0
  for i = 1, #s do
    local ch = s:sub(i, i)
    local prev = i > 1 and s:sub(i - 1, i - 1) or ""
    -- Allow clean break before camelCase transitions inside long identifiers
    if run >= 8 and prev:match("%l") and ch:match("%u") then
      table.insert(out, "\\allowbreak{}")
      run = 0
    end
    table.insert(out, escape_latex(ch))
    run = run + 1
    if ch:match("%x") then hexrun = hexrun + 1 else hexrun = 0 end
    if ch:match("[_/.,:%-]") and not (ch == "-" and prev == " ") then
      table.insert(out, "\\allowbreak{}")
      run = 0
    elseif hexrun >= 14 then
      -- Wrap 40-char git commit SHAs cleanly
      table.insert(out, "\\allowbreak{}")
      run = 0
      hexrun = 0
    end
  end
  return pandoc.RawInline("latex", "\\texttt{" .. table.concat(out) .. "}")
end

function Str(el)
  if FORMAT ~= "latex" then
    return nil
  end
  if el.text:find("doi:") or el.text:find("arXiv:") then
    local escaped = escape_latex(el.text):gsub("/", "/\\allowbreak{}"):gsub(":", ":\\allowbreak{}")
    return pandoc.RawInline("latex", escaped)
  end
  return nil
end
