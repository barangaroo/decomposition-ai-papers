# Algebraic Descents for Fermat–Catalan Families with One Square

This note records elementary, exact algebraic descents for primitive solutions $(x, y, z) \in \mathbb{Z}_{>0}^3$, $\gcd(x, y) = \gcd(y, z) = \gcd(x, z) = 1$, to Fermat–Catalan equations with one exponent equal to $2$ and height
\[
 M = \max(x^2, y^j, z^k) < 2^H.
\]
Two consequences follow:
1. **Height reduction for exact finite enumeration**: For $(2, 4, k)$ ($k \ge 5$) and $(2, 3, 2r)$ ($r \ge 4$), factorization over $\mathbb{Z}$ and $\mathbb{Z}[i]$ reduces the search height by a factor of $2$ (or more), extending exact 128-bit certification well past $H = 160$ for $(2, 4, k)$ and $H = 114$ for $(2, 3, 2r)$.
2. **Elimination of order-$2$ primes**: For large subfamilies of $(2, 2r, k)$ ($r \ge 3, k \ge 5$), $(2, 2r, 2s)$ ($r, s \ge 3$), and $(2, 4, 2s)$ ($s \ge 4$), factorization either yields an immediate contradiction with Corollary 7.3 (`cor:witness`) of OpenAI's *Beal's conjecture and primes of order three* (December 14, 2026; hereafter **Paper 1**), or eliminates every prime divisor $p \ge 3$ of order $2$, leaving at most $v_2 \in \{1, 2\}$ at the single prime $p = 2$.

All statements below are proved unconditionally from unique factorization in $\mathbb{Z}$ and $\mathbb{Z}[i]$ (except where Corollary 7.3 of Paper 1 is explicitly invoked).

---

## Lemma D1 (Half-height descent for $(2, 2r, k)$, $r \ge 2$, $k \ge 5$)

Let $(x, y, z) \in \mathbb{Z}_{>0}^3$ be pairwise coprime, $r \ge 2$, $k \ge 5$, and $M = \max(x^2, y^{2r}, z^k) < 2^H$. Set $M_{1/2} = \lfloor \sqrt{2^H - 1} \rfloor$, so $\max(x, y^r) \le M_{1/2}$.

### Case 1A: $x^2 + y^{2r} = z^k$
1. Since $x, y$ are coprime, $x^2 + y^{2r} \equiv 1$ or $2 \pmod 4$. As $k \ge 2$, $4 \nmid z^k$ forces $z$ to be odd, hence $x$ and $y$ have opposite parity. Also $z > 1$ because $x^2 + y^{2r} \ge 2$.
2. In the Euclidean domain $\mathbb{Z}[i]$, $(x + i y^r)(x - i y^r) = z^k$. Any Gaussian prime $\pi$ dividing both factors divides their sum $2x$ and difference $2i y^r$, hence divides $2 = -i(1+i)^2$ since $\gcd(x, y) = 1$; this contradicts $z$ odd. Thus $\gcd_{\mathbb{Z}[i]}(x + i y^r, x - i y^r) = 1$.
3. By unique factorization in $\mathbb{Z}[i]$, there exist a unit $u \in \{\pm 1, \pm i\}$ and a Gaussian integer $\alpha = a + bi$ with $\gcd(a, b) = 1$, $a \not\equiv b \pmod 2$, and $a^2 + b^2 = z$ such that $x + i y^r = u \alpha^k$.
4. Replacing $\alpha$ by $v \alpha$ ($v \in \{\pm 1, \pm i\}$) and optionally conjugating maps $\alpha$ into the closed sector $0 \le b \le a$ while replacing $u \alpha^k$ by $u' \alpha_0^k$ or $u' \overline{\alpha_0^k}$ ($u' \in \{\pm 1, \pm i\}$). Hence $\{x, y^r\} = \{|\operatorname{Re}(\alpha_0^k)|, |\operatorname{Im}(\alpha_0^k)|\}$ for some coprime pair $(a, b)$ with $0 < b < a$, $a \not\equiv b \pmod 2$, and $a^2 + b^2 = z \le \lfloor (2^H - 1)^{1/k} \rfloor$. (The boundary $b = 0$ gives $z = 1$, impossible; $b = a$ with $\gcd(a, b) = 1$ gives $z = 2$, even, impossible.) Since $z \ge 5$, necessarily $5^k < 2^H$.
5. Furthermore $|\operatorname{Re}(\alpha_0^k)|, |\operatorname{Im}(\alpha_0^k)| \le |\alpha_0|^k = z^{k/2} < 2^{H/2}$, so for $H \le 248$ all intermediate products in computing $(a + bi)^k$ fit strictly inside signed 128-bit integers (`__int128`).

### Case 1B: $|x^2 - y^{2r}| = z^k$ with $z$ odd
1. Since $z$ is odd, $x$ and $y$ have opposite parity, so $|x - y^r|$ and $x + y^r$ are odd and coprime (any common prime divides $2x$ and $2y^r$, hence equals $2$, impossible).
2. Because $|x - y^r| (x + y^r) = z^k$ and $|x - y^r| < x + y^r$, unique factorization in $\mathbb{Z}$ gives unique odd integers $1 \le a < b$ with $\gcd(a, b) = 1$, $ab = z$, such that
   \[
    |x - y^r| = a^k, \qquad x + y^r = b^k.
   \]
   Since $\max(x, y^r) = (a^k + b^k)/2$, the height bound $M < 2^H$ is equivalent to $a^k + b^k \le 2 M_{1/2}$ (note $z^k = a^k b^k < ((a^k + b^k)/2)^2 < 2^H$ automatically by AM–GM).
3. Solving for $(x, y^r)$ yields:
   - If $y^{2r} - x^2 = z^k$: $2 y^r = b^k + a^k$ and $2 x = b^k - a^k$.
   - If $x^2 - y^{2r} = z^k$: $2 y^r = b^k - a^k$ and $2 x = b^k + a^k$.

### Case 1C: $|x^2 - y^{2r}| = z^k$ with $z$ even
1. Since $2 \mid z$ and $\gcd(x, y) = 1$, both $x$ and $y$ are odd. Thus $|x - y^r|$ and $x + y^r$ are even with sum $2 \max(x, y^r) \equiv 2 \pmod 4$, so one factor has $v_2 = 1$ and the other has $v_2 = k v_2(z) - 1 \ge k - 1 \ge 4$.
2. Moreover $\gcd(|x - y^r|, x + y^r) = 2$. Writing $v_2(z) = e \ge 1$ and $z = 2^e a b_0$ with $a, b_0$ odd coprime and setting $b = 2^{e-1} b_0 \ge 1$, we obtain
   \[
    \{|x - y^r|,\, x + y^r\} = \{2 a^k,\, 2^{k-1} b^k\}
   \]
   with $a \ge 1$ odd, $b \ge 1$ (of arbitrary parity), $\gcd(a, b) = 1$, and $z = 2ab$.
3. Here $\max(x, y^r) = a^k + 2^{k-2} b^k \le M_{1/2}$ (automatically implying $z^k = 2^k a^k b^k < (a^k + 2^{k-2} b^k)^2 < 2^H$ since $4 a^k \cdot 2^{k-2} b^k = 2^k a^k b^k \le (a^k + 2^{k-2} b^k)^2$ with strict inequality as $a^k$ is odd and $2^{k-2} b^k$ is even), and:
   - If $y^{2r} - x^2 = z^k$: $y^r = a^k + 2^{k-2} b^k$ and $x = |2^{k-2} b^k - a^k|$.
   - If $x^2 - y^{2r} = z^k$: $y^r = |2^{k-2} b^k - a^k|$ and $x = a^k + 2^{k-2} b^k$.

**Calibration for $r = 2$ ($(2, 4, k)$)**:
- $2^5 + 7^2 = 3^4$ ($x=7, y=3, z=2, k=5$) appears in Case 1C with $a=1, b=1$: $1^5 + 2^3 \cdot 1^5 = 9 = 3^2$, $|8 - 1| = 7$.
- $3^5 + 11^4 = 122^2$ ($x=122, y=11, z=3, k=5$) appears in Case 1B with $a=1, b=3$: $(3^5 - 1^5)/2 = 121 = 11^2$, $(3^5 + 1^5)/2 = 122$.

---

## Proposition D2 (Order-$2$-free reductions and Corollary 7.3 eliminations)

Recall **Paper 1, Corollary 7.3 (`cor:witness`)**: *In every primitive sum $T_1 + T_2 + T_3 = 0$ of $3$-full nonzero rational integers, at least two terms each have a prime divisor $p \ge 5$ of order exactly $3$ (i.e., $P(T_i) > 1$).* Recall also that $1$ is $m$-full for every $m \ge 1$ and $P(1) = 1$.

### Part (a): $|x^2 - y^{2r}| = z^k$ for $r \ge 3$ and $k \ge 5$
1. **If $z$ is even**: Lemma D1 Case 1C gives $2^{k-2} b^k \pm a^k = \pm y^r$ with $a, b, y \ge 1$, $a$ odd, $\gcd(a, b) = 1$. The three terms $U = 2^{k-2} b^k$, $V = a^k$, $W = y^r$ are nonzero and pairwise coprime (since $\gcd(U, V) = \gcd(2^{k-2} b^k, a^k) = 1$). Every prime divisor of $U$ has order at least $\min(k-2, k) \ge 3$ (with $v_2(U) \ge 3$ and all odd $p \mid U$ having $v_p(U) \ge k \ge 5$), so $U$ is $3$-full and $P(U) = 1$. Every prime divisor of $V$ has order $\ge k \ge 5$, so $V$ is $3$-full and $P(V) = 1$. Every prime divisor of $W$ has order $\ge r \ge 3$, so $W$ is $3$-full. This contradicts Paper 1 Corollary 7.3. Hence **no primitive solution exists with $2 \mid z$**.
2. **If $z$ is odd and $y$ is even**: Lemma D1 Case 1B gives $b^k \pm a^k = 2 y^r$ with $1 \le a < b$ odd, $\gcd(a, b) = 1$, $2 \mid y$. Set $U = b^k$, $V = a^k$, $W = 2 y^r$. Then $U, V, W$ are nonzero and pairwise coprime; $U, V$ are $5$-full ($P(U) = P(V) = 1$); and $v_2(W) = 1 + r v_2(y) \ge 1 + r \ge 4$ while all odd $p \mid W$ satisfy $v_p(W) \ge r \ge 3$, so $W$ is $3$-full. This contradicts Paper 1 Corollary 7.3. Hence **no primitive solution exists with $2 \nmid z$ and $2 \mid y$**.
3. **Remaining case ($z$ odd, $y$ odd)**: Lemma D1 Case 1B gives $b^k \pm a^k = 2 y^r$ with $1 \le a < b$ odd, $\gcd(a, b) = 1$, $y \ge 1$ odd. Every prime $p \ge 3$ divides $b^k, a^k, 2y^r$ to order $\ge 5, \ge 5, \ge 3$ respectively; there are **zero primes $p \ge 3$ of order $2$**, and only $v_2(2y^r) = 1$ at $p = 2$. (Moreover, for $k$ even, $x^2 - y^{2r} = z^k$ is impossible mod $4$ since $x$ is even and $y, z$ are odd.)

### Part (b): $(2, 2r, 2s)$ for $r \ge 3$ and $s \ge 3$
Consider primitive $(x, y, z) \in \mathbb{Z}_{>0}^3$ solving a permutation of $x^2, y^{2r}, z^{2s}$.
1. **$y^{2r} + z^{2s} = x^2$**: Mod $4$ forces $x$ odd and one of $y, z$ even; by symmetry take $2 \mid z$ and $2 \nmid y$. The primitive Pythagorean triple $(y^r, z^s, x)$ satisfies $z^s = 2 u v$, $y^r = u^2 - v^2$, $x = u^2 + v^2$ ($u > v \ge 1$, $\gcd(u, v) = 1$, $u \not\equiv v \pmod 2$). Since $2 u v = z^s$, writing $e = v_2(z) \ge 1$ gives $\{u, v\} = \{2^{s-1} a^s, b^s\}$ with $a \ge 1$ ($v_2(a) = e - 1$), $b \ge 1$ odd, $\gcd(a, b) = 1$. Thus
   \[
    y^r = \pm\bigl(2^{2s-2} a^{2s} - b^{2s}\bigr).
   \]
   Since $s \ge 3$, $2s - 2 \ge 4$ and $2s \ge 6$, so $2^{2s-2} a^{2s}$ and $b^{2s}$ are $4$-full (hence $P = 1$), $y^r$ is $3$-full, and all three terms are nonzero and pairwise coprime. This contradicts Paper 1 Corollary 7.3. Hence **no primitive solution exists to $y^{2r} + z^{2s} = x^2$**.
2. **$x^2 + y^{2r} = z^{2s}$ with $y$ even**: The primitive Pythagorean triple $(x, y^r, z^s)$ gives $y^r = 2uv$, $x = u^2 - v^2$, $z^s = u^2 + v^2$, so $\{u, v\} = \{2^{r-1} a^r, b^r\}$ ($a \ge 1$, $b \ge 1$ odd, $\gcd(a, b) = 1$) and
   \[
    2^{2r-2} a^{2r} + b^{2r} = z^s.
   \]
   Since $r \ge 3$ and $s \ge 3$, both terms on the left are $4$-full ($P = 1$) and $z^s$ is $3$-full, contradicting Paper 1 Corollary 7.3. Hence **no primitive solution exists with $2 \mid y$**.
3. **Remaining case ($x^2 + y^{2r} = z^{2s}$ with $y$ odd, $x$ even)**: Here $y^r = u^2 - v^2 = (u - v)(u + v)$ with $u - v, u + v$ odd coprime, so $u - v = a^r$, $u + v = b^r$ ($1 \le a < b$ odd, $\gcd(a, b) = 1$) and
   \[
    a^{2r} + b^{2r} = 2 z^s \qquad (a, b, z \text{ odd},\; 2r \ge 6,\; s \ge 3).
   \]
   Again there are **zero order-$2$ primes at $p \ge 3$**, and only $v_2(2z^s) = 1$ at $p = 2$.

### Part (c): $(2, 4, 2s)$ for $s \ge 4$
(Note: for $s = 2$, $(2, 4, 4)$ has no nontrivial primitive solutions by Paper 1 Lemma 9.2 `lem:quartic-square`, i.e., Fermat's descent.)
1. **$y^4 + z^{2s} = x^2$ with $z$ even** ($x, y$ odd): $z^s = 2uv$, $y^2 = u^2 - v^2$, $x = u^2 + v^2$. Mod $4$ gives $y^2 \equiv 1 \pmod 4$, forcing $u$ odd and $v$ even. Hence $v = 2^{s-1} a^s$, $u = b^s$ ($a \ge 1$, $b \ge 1$ odd, $\gcd(a, b) = 1$), so $(b^s - y)(b^s + y) = 2^{2s-2} a^{2s}$. Since $b, y$ are odd and coprime, $\gcd(b^s - y, b^s + y) = 2$, giving $\{b^s - y, b^s + y\} = \{2 c^{2s}, 2^{2s-3} d^{2s}\}$ with $c \ge 1$ odd, $d \ge 1$, $\gcd(c, d) = 1$. Adding and dividing by $2$ yields
   \[
    b^s = c^{2s} + 2^{2s-4} d^{2s}.
   \]
   For $s \ge 4$, $2s - 4 \ge 4$, $2s \ge 8$, and $s \ge 4$, so all three terms are nonzero, pairwise coprime, and $4$-full, contradicting Paper 1 Corollary 7.3. Hence **no primitive solution exists**.
2. **$x^2 + z^{2s} = y^4$ with $z$ even** ($x, y$ odd): $z^s = 2uv$, $x = u^2 - v^2$, $y^2 = u^2 + v^2$, so $\{u, v\} = \{2^{s-1} a^s, b^s\}$ and $(y - b^s)(y + b^s) = 2^{2s-2} a^{2s}$. Factoring identically gives $\{y - b^s, y + b^s\} = \{2 c^{2s}, 2^{2s-3} d^{2s}\}$ ($c$ odd, $\gcd(c, d) = 1$). Subtracting and dividing by $2$ yields
   \[
    b^s = |2^{2s-4} d^{2s} - c^{2s}|,
   \]
   again three pairwise coprime nonzero $4$-full integers for $s \ge 4$, contradicting Paper 1 Corollary 7.3. Hence **no primitive solution exists**.
3. **$x^2 + y^4 = z^{2s}$ and $y^4 + z^{2s} = x^2$ with $z$ odd**:
   - If $y$ is even ($x, z$ odd): $y^2 = 2uv \implies \{u, v\} = \{2 a^2, b^2\}$ ($a \ge 1$, $b \ge 1$ odd, $\gcd(a, b) = 1$), giving $z^s = 4 a^4 + b^4$ (for $x^2 + y^4 = z^{2s}$) or $z^s = |4 a^4 - b^4|$ (for $y^4 + z^{2s} = x^2$). If $a$ is even, $v_2(4 a^4) \ge 6$, so all three terms are $4$-full, contradicting Paper 1 Corollary 7.3. If $a$ is odd, every prime $p \ge 3$ divides $4 a^4, b^4, z^s$ to order $\ge 4$, with only $v_2(4 a^4) = 2$ at $p = 2$.
   - If $y$ is odd ($x$ even, $z$ odd, which can occur only for $x^2 + y^4 = z^{2s}$ since $y^4 + z^{2s} \equiv 2 \pmod 4$ is not a square): $y^2 = u^2 - v^2 \implies u - v = a^2, u + v = b^2$, giving $a^4 + b^4 = 2 z^s$ ($a, b, z$ odd), with every $p \ge 3$ of order $\ge 4$ and only $v_2(2z^s) = 1$ at $p = 2$.
4. **Remaining subcase of $(2, 4, 2s)$**: $x^2 + z^{2s} = y^4$ with $z$ odd, $x$ even, which gives $a^{2s} + b^{2s} = 2 y^2$ ($a, b$ odd coprime).

### Part (d): Same-side $x^2 + y^{2r} = z^k$ for $r \ge 3$ and $k \ge 5$ (Gaussian-integer sum)
By Lemma D1 Case 1A, $z$ is odd and $x + i y^r = u \alpha^k$ in $\mathbb{Z}[i]$ with $u \in \{\pm 1, \pm i\}$, $\alpha = a + bi$, $\gcd(a, b) = 1$, $a \not\equiv b \pmod 2$, $N(\alpha) = z \ge 5$. Subtracting the complex conjugate $x - i y^r = \bar{u} \bar{\alpha}^k$ yields
\[
 T_1 + T_2 + T_3 = 0 \qquad \text{in } \mathbb{Z}[i],
\]
where $T_1 = u \alpha^k$, $T_2 = -\bar{u} \bar{\alpha}^k$, and $T_3 = -2 i y^r$.
1. **Nonzero and pairwise coprime in $\mathbb{Z}[i]$**: $y \ge 1$ and $z \ge 5$ give $T_1 T_2 T_3 \ne 0$. Any Gaussian prime $\pi$ dividing both $T_1$ and $T_2$ divides $\alpha$ and $\bar{\alpha}$, hence divides $2a$ and $2b$, hence divides $2 = -i(1+i)^2$; this forces $2 \mid N(\alpha) = z$, contradicting $z$ odd. Thus $\gcd_{\mathbb{Z}[i]}(T_1, T_2) = 1$, so $T_1, T_2, T_3$ are pairwise coprime in $\mathbb{Z}[i]$.
2. **Prime ideal orders**:
   - Every Gaussian prime $\pi \mid T_1$ (resp. $\pi \mid T_2$) satisfies $v_\pi(T_1) \ge k \ge 5$ (resp. $v_\pi(T_2) \ge k \ge 5$). Since $3 \equiv 3 \pmod 4$ is inert in $\mathbb{Z}[i]$ and $\gcd(a, b) = 1$, we have $3 \nmid T_1 T_2$.
   - Every Gaussian prime $\pi \mid T_3$ with $\pi \ne (1+i)$ divides $y$, so $v_\pi(T_3) = r v_\pi(y) \ge r \ge 3$.
   - At the unique prime $\pi = (1+i)$ above $2$, $v_{1+i}(T_3) = 2 + 2 r v_2(y)$, which is $\ge 2 + 2r \ge 8$ if $2 \mid y$ (making all three terms $3$-full everywhere in $\mathbb{Z}[i]$, and $4$-full everywhere for $r \ge 4$), and equals $2$ if $2 \nmid y$.
3. **Moduli and nonrationality note**: $|T_1| = |T_2| = |\alpha|^k = z^{k/2}$ and $|T_3| = 2 y^r < 2 z^{k/2}$ (note $|T_3|$ can exceed $|T_1|$ up to $2 z^{k/2}$, so $\max(|T_1|, |T_2|, |T_3|) < 2 z^{k/2}$). When applying spectral height bounds over $\mathbb{Q}(i)$, nonrationality of cover marks must be verified directly over $\mathbb{Q}(i)$ (Paper 1 Lemma 3.1 applies over $\mathbb{Q}$).
Thus there are **zero order-$2$ primes at every rational prime $p \ge 3$**, in direct analogy with Paper 1 Theorem 1.3 (`thm:eisenstein`) over $\mathbb{Z}[\zeta_3]$.

---

## Lemma D3 (Double-factorization descent for $(2, 3, 2r)$, $r \ge 4$)

Let $(x, y, z) \in \mathbb{Z}_{>0}^3$ be pairwise coprime, $r \ge 4$, and $M = \max(x^2, y^3, z^{2r}) < 2^H$. Set $M_{1/2} = \lfloor \sqrt{2^H - 1} \rfloor$ and $Y_{\max} = \lfloor (2^H - 1)^{1/3} \rfloor$.

### Case 2A: $x^2 + z^{2r} = y^3$
1. Mod $4$ forces $y$ odd ($x, z$ opposite parity). Over $\mathbb{Z}[i]$, $(x + i z^r)(x - i z^r) = y^3$ has coprime factors. Every unit in $\{\pm 1, \pm i\}$ is a cube, so $x + i z^r = (a + bi)^3$ with $a^2 + b^2 = y \le Y_{\max}$, $\gcd(a, b) = 1$, $a \not\equiv b \pmod 2$. Replacing $a, b$ by $|a|, |b|$ preserves $x, z^r > 0$, giving $a, b \ge 1$ and
   \[
    x = |a(a^2 - 3b^2)|, \qquad z^r = |b(3a^2 - b^2)|.
   \]
2. Since $\gcd(a, b) = 1$, we have $\gcd(b, 3a^2 - b^2) \in \{1, 3\}$:
   - **If $3 \nmid b$**: $b = u^r$, $|3a^2 - b^2| = v^r$ ($u, v \ge 1$, $3 \nmid uv$, $\gcd(u, v) = 1$), so $3 a^2 = u^{2r} \pm v^r$ with $u^r \le \sqrt{Y_{\max}} < 2^{H/6}$ and $v^r < 3 Y_{\max} < 3 \cdot 2^{H/3}$.
   - **If $3 \mid b$**: write $b = 3 b_0$. Since $3 \nmid a$, $3 a^2 - b^2 = 3(a^2 - 3 b_0^2)$ has $v_3(3 a^2 - b^2) = 1$ exactly. Hence $v_3(b) \equiv r - 1 \pmod r$, giving $b = 3^{r-1} u^r$ ($u \ge 1$, possibly $3 \mid u$) and $|a^2 - 3 b_0^2| = v^r$ ($v \ge 1$, $3 \nmid v$, $\gcd(u, v) = 1$), so
     \[
      a^2 = 3^{2r-3} u^{2r} \pm v^r, \qquad 3^{r-1} u^r \le \sqrt{Y_{\max}},\quad v^r \le Y_{\max}.
     \]
   *(Calibration: $33^8 + 1549034^2 = 15613^3$ has $r = 4, u = 1, v = 11$, descending to $122^2 = 3^5 \cdot 1^8 + 11^4$.)*

### Case 2B: $|x^2 - z^{2r}| = y^3$ with $y$ odd
1. As in Lemma D1 Case 1B, $\{|x - z^r|, x + z^r\} = \{a^3, b^3\}$ with $1 \le a < b$ odd, $\gcd(a, b) = 1$, $a^3 + b^3 \le 2 M_{1/2}$, and $2 z^r = b^3 + a^3$ (if $z^{2r} > x^2$) or $b^3 - a^3$ (if $x^2 > z^{2r}$).
2. Setting $A = \pm a$, $B = b$ gives $A^3 + B^3 = S \cdot Q = 2 z^r$ with $S = B + A > 0$ even, $Q = B^2 - AB + A^2 > 0$ odd, and $\gcd(S, Q) \in \{1, 3\}$. If $3 \mid S$, then $Q = S^2 - 3AB$ has $v_3(Q) = 1$ exactly (since $3 \nmid AB$). Thus:
   - If $3 \nmid z$: $S = 2 u^r$, $Q = v^r$ ($u, v \ge 1$, $v$ odd, $3 \nmid uv$, $\gcd(u, v) = 1$).
   - If $3 \mid z$: $S = 2 \cdot 3^{r-1} u^r$, $Q = 3 v^r$ ($u \ge 1$, $v \ge 1$ odd, $3 \nmid v$, $\gcd(u, v) = 1$).
3. Recovery: $4 Q - S^2 = 3 (B - A)^2$, so $(4Q - S^2)/3$ is a positive square $D^2$ with $B = (S + D)/2$, $A = (S - D)/2$. Bounds: $S < 2 (2 M_{1/2})^{1/3} \approx 2^{(H+8)/6}$ and $Q < 3 (2 M_{1/2})^{2/3} \approx 3 \cdot 2^{(H+2)/3}$.

### Case 2C: $|x^2 - z^{2r}| = y^3$ with $y$ even
1. Here $x, z$ are odd and $\gcd(|x - z^r|, x + z^r) = 2$, so $\{|x - z^r|, x + z^r\} = \{2 a^3, 4 b^3\}$ with $a \ge 1$ odd, $b \ge 1$ (where $v_2(b) = v_2(y) - 1$), $\gcd(a, b) = 1$, $y = 2ab$, and $a^3 + 2 b^3 \le M_{1/2}$.
2. Thus $z^r = a^3 + 2 b^3$ (when $z^{2r} > x^2$) or $z^r = |2 b^3 - a^3|$ (when $x^2 > z^{2r}$), with $a < 2^{H/6}$ odd and $b < 2^{(H-2)/6}$.
   *(Calibration: $1^8 + 2^3 = 3^2$ has $a=1, b=1, 2b^3-a^3=1$; $43^8 + 96222^3 = 30042907^2$ has $a=237, b=203, 2b^3-a^3=43^4$.)*

---

## Lemma D4 (Reduction of $(2, 3, 3r)$, $r \ge 3$, to $A^3 + B^3 = C^2$)

Every primitive solution $(x, y, z) \in \mathbb{Z}_{>0}^3$ to any orientation of $(2, 3, 3r)$ ($r \ge 3$) satisfies $A^3 + B^3 = C^2$ with $C = x > 0$ and $(A, B) \in \{(y, z^r), (-y, z^r), (y, -z^r)\}$, pairwise coprime. Over $\mathbb{Z}$, $(A+B)(A^2 - AB + B^2) = C^2$ with $\gcd(A+B, A^2-AB+B^2) \in \{1, 3\}$; hence either $A + B = u^2, A^2 - AB + B^2 = v^2$ ($3 \nmid C$) or $A + B = 3 u^2, A^2 - AB + B^2 = 3 v^2$ ($3 \mid C$), which gives the classical finite family of degree-$(4, 4, 6)$ binary-form parameterizations of $A^3 + B^3 = C^2$ (with parameter size $\lesssim C^{1/6} < 2^{H/12}$). Note also that the direct CRT Mordell-curve enumerator `fc_power_search p3_pk` already covers all $k \ge 9$ (including every $k = 3r$, $r \ge 3$) directly up to $H \ge 95$ without invoking any parameterization.
