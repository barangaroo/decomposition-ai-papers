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
    local nxt = i < #s and s:sub(i + 1, i + 1) or ""
    local keep_flag = ch == "-" and (prev == " " or prev == "-" or prev == "" or nxt == "-")
    if ch:match("[_/.,:%-]") and not keep_flag then
      table.insert(out, "\\allowbreak{}")
      run = 0
    elseif run >= 14 and ch:match("%x") then
      -- Wrap 40-char git commit SHAs cleanly
      table.insert(out, "\\allowbreak{}")
      run = 0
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

function CodeBlock(el)
  if FORMAT ~= "latex" then
    return nil
  end
  return pandoc.RawBlock("latex", "\\begin{Verbatim}[breaklines,breakanywhere,fontsize=\\small]\n" .. el.text .. "\n\\end{Verbatim}")
end

function Math(el)
  if FORMAT ~= "latex" then
    return nil
  end
  if el.mathtype ~= "DisplayMath" and #el.text < 110 then
    return nil
  end
  local body = el.text
  local tag = ""
  local t = body:match("\\tag%b{}")
  if t then
    tag = t
    body = body:gsub("\\tag%b{}", "", 1)
  end
  local mw = (tag ~= "") and "0.86\\linewidth" or "\\linewidth"
  return pandoc.RawInline("latex", "\\begin{equation*}\\adjustbox{max width=" .. mw .. "}{$\\displaystyle " .. body .. "$}" .. tag .. "\\end{equation*}")
end

-- First pass: punctuation right after a long inline formula (which Math turns into a display) goes inside it,
-- so the next line does not start with "." or ",".
local function pull_punct(inl)
  for i = 1, #inl - 1 do
    local a, b = inl[i], inl[i + 1]
    if a.t == "Math" and a.mathtype ~= "DisplayMath" and #a.text >= 110 and b.t == "Str" then
      local p, rest = b.text:match("^([%.,;:])(.*)$")
      if p then
        a.text = a.text .. p
        b.text = rest
      end
    end
  end
  return inl
end

return {
  { Inlines = pull_punct },
  { Code = Code, Str = Str, CodeBlock = CodeBlock, Math = Math },
}
