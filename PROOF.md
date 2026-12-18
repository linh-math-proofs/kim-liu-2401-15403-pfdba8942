# Linear extremal average degree for hypercube subdivisions

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/kim-liu-2401-15403-pfdba8942>
- **Source problem:** arXiv:2401.15403
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25031498>
- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-18-000091](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000091&version=1)
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

We answer Problem~D of Kim, Liu, Tang, Wang, Yang, and Yang (*J.~Combin.\ Theory Ser.~B* **177** (2026), 67--104) in the negative: no function $q(d) = o(d 2^d)$ guarantees a subdivision of the $d$-dimensional hypercube $Q_d$ in every graph of average degree at least $q(d)$. More generally, for every integer $r \ge 1$ and every finite simple graph $H$ on $h \ge 3$ vertices with $m = e(H)$ edges satisfying $h^{3h} \le 2^{2rm}$, we construct a simple bipartite $TH$-free graph $G$ on at most $\max(h - 1, \lfloor m/3 \rfloor)$ vertices with average degree $d(G) \ge 2^{-(r+5)} e(H)$, and extend this to every vertex count $N \ge |V(G)|$ with $d(G_N) > 2^{-(r+6)} e(H)$ whenever $H$ is connected. Taking $H = Q_d$ with $r = 3$ yields bipartite $TQ_d$-free graphs with $d(G_d) \ge \frac{1}{512} d 2^d$ for all $d \ge 2$, showing that the extremal average degree forcing a subdivision of $Q_d$ is $\Theta(d 2^d)$---in contrast to $\Theta(2^d)$ for $Q_d$-minors. Taking $r = \lceil 3/\gamma \rceil$ extends Proposition~1.2 of Kim et al.\ from $d(H) \ge 128 \log h$ to $d(H) \ge \gamma \log_2 h$ for every constant $\gamma > 0$.

## Introduction and main results

Combining Mader's theorem on highly connected subgraphs~\cite{Mader1972} with the linkage theorem of Bollob\'as and Thomason~\cite{BollobasThomason1996} (with a sharpened constant via Thomas and Wollan~\cite{ThomasWollan2005}), every graph with average degree at least $100\,e(H)$ contains a subdivision $TH$ of any graph $H$ without isolated vertices; Kim, Liu, Tang, Wang, Yang, and Yang~\cite[Theorem~1.1]{KimEtAl2026} recently strengthened this linear-in-$e(H)$ bound to balanced subdivisions. Understanding when a sublinear bound $o(e(H))$ suffices has been an active theme since Jung~\cite{Jung1970} observed that $\Omega(k^2)$ is necessary for $TK_k$. Answering a question of Wood for $K_{k,k}$, Im, Kim, Kim, and Liu~\cite[Proposition~1.5]{ImEtAl2025} showed that bipartiteness of $H$ does not permit a sublinear bound when $H$ is dense ($d(H) = \Omega(|V(H)|)$). Kim et al.~\cite[Proposition~1.2]{KimEtAl2026} pushed this linear-in-$e(H)$ barrier down to logarithmically dense graphs with $d(H) \ge 128\log h$, while proving sublinear bounds below that density for biseparable graphs (Theorem~1.4) and for certain Cartesian powers of bounded-degree bipartite planar graphs (Theorem~1.6). Noting that Hendrey, Norin, and Wood~\cite[Corollary~9.9]{HendreyNorinWood2022} proved that the minor extremal function of the $d$-dimensional hypercube $Q_d$ is $c(Q_d) = \Theta(2^d)$, whereas Theorem~1.6 does not reach $Q_d$, Kim, Liu, Tang, Wang, Yang, and Yang~\cite[Section~1.3, Problem~D]{KimEtAl2026} posed the following problem:
\begin{quote}
*For given $d \in \N$, does there exist $q(d) = o(d 2^d)$, such that every graph with average degree at least $q(d)$ contains a subdivision of $Q_d$?*
\end{quote}

We answer Problem~D in the negative: the extremal average degree forcing a subdivision of $Q_d$ is $\Theta(d 2^d)$, separating $Q_d$-subdivisions from $Q_d$-minors by a factor of $d$. To see why Proposition~1.2 of~\cite{KimEtAl2026} stopped at $d(H) \ge 128\log h$ and missed $Q_d$ (which has $d(Q_d) = d = \log_2 |V(Q_d)|$), recall that its proof samples a random bipartite graph $G(A, B, \frac{1}{2})$ at fixed edge density $\frac{1}{2}$. Its Chernoff tail $e^{-e(H)/32}$ overcomes the injection count only when $d(H) \ge 128\ln h$, and fixed density $\frac{1}{2}$ cannot avoid $TQ_d$ at all: Riordan~\cite{Riordan2000} proved that for every constant $p > \frac{1}{4}$, the random graph $G(2^d, p)$ asymptotically almost surely contains a spanning unsubdivided copy of $Q_d$. Lowering the edge density inside $K_{a,a}$ to $D^{-1} = 2^{-(r+2)}$ (specifically $\frac{1}{32}$ for $Q_d$) drops well below the $\frac{1}{4}$ threshold while keeping the average degree linear in $e(H)$. Passing from independent random edges to a uniform fixed-edge-count ensemble inside $K_{a,a}$ further eliminates concentration inequalities and yields an elementary finite pigeonhole argument valid at every $h \ge 3$ with no asymptotic slack.

Throughout, all graphs are finite and simple, and $\N = \{1, 2, \dots\}$. For a nonempty graph $G$, we write $e(G) = |E(G)|$ and $d(G) = 2e(G)/|V(G)|$. The $d$-dimensional hypercube $Q_d$ has vertex set $\{0,1\}^d$, with two vertices adjacent when they differ in exactly one coordinate, so $Q_d$ is connected and $d$-regular with $|V(Q_d)| = 2^d$ and $e(Q_d) = d 2^{d-1}$. We write $TH \subseteq G$ when $G$ contains a subdivision of $H$: an injection $f : V(H) \to V(G)$ together with simple paths $P_e$ in $G$ between $f(u)$ and $f(v)$ for each edge $e = \{u, v\} \in E(H)$, such that the internal vertex sets $\Int(P_e) = V(P_e) \setminus \{f(u), f(v)\}$ are pairwise disjoint and avoid $f(V(H))$.

**Theorem.** 
Let $r \ge 1$ be an integer, and let $H$ be a finite simple graph on $h = |V(H)| \ge 3$ vertices with $m = e(H)$ edges satisfying
\begin{equation}
h^{3h} \le 2^{2rm}.
\end{equation}
Set $D = 2^{r+2}$ and
\[
n = \begin{cases}
h - 1 & \text{if } 3m \le 8Dh, \\
2\lfloor m/6 \rfloor & \text{if } 3m > 8Dh.
\end{cases}
\]

- There exists a finite simple bipartite graph $G$ on $n$ vertices such that $TH \not\subseteq G$ and
\[
d(G) \ge 2^{-(r+5)} e(H).
\]

- If $H$ is connected, then for every integer $N \ge n$ there exists a finite simple bipartite graph $G_N$ on $N$ vertices such that $TH \not\subseteq G_N$ and
\[
d(G_N) > 2^{-(r+6)} e(H).
\]

The hypothesis $h \ge 3$ is sharp: for $h = 2$, the graph $H = K_2 = Q_1$ satisfies~(eq:power-threshold) at $r = 3$, yet every graph with positive average degree contains an edge and hence $TK_2$.

Specializing Theorem~(thm:master) to $H = Q_d$ with $r = 3$ resolves Problem~D in the negative.

**Corollary.** 
For every integer $d \ge 2$, let $n(d) = 2^d - 1$ if $2 \le d \le 170$ and $n(d) = 2\lfloor d 2^{d-1}/6 \rfloor$ if $d \ge 171$.

- There exists a finite simple bipartite graph $G_d$ on $n(d)$ vertices with $TQ_d \not\subseteq G_d$ and
\[
d(G_d) \ge \frac{1}{512}\, d 2^d.
\]

- For every integer $N \ge n(d)$, there exists a finite simple bipartite graph $G_{d,N}$ on $N$ vertices with $TQ_d \not\subseteq G_{d,N}$ and
\[
d(G_{d,N}) > \frac{1}{1024}\, d 2^d.
\]

In particular, there does not exist a function $q : \N \to \R$ with $q(d) = o(d 2^d)$ such that for every $d \in \N$, every graph $G$ with $d(G) \ge q(d)$ contains a subdivision of $Q_d$.

Specializing Theorem~(thm:master) to $r = \lceil 3/\gamma \rceil$ removes the $128 \log h$ threshold in~\cite[Proposition~1.2]{KimEtAl2026} down to an arbitrary positive multiple of $\log_2 h$.

**Corollary.** 
Let $\gamma > 0$, and let $H$ be a finite simple graph on $h = |V(H)| \ge 3$ vertices with $d(H) \ge \gamma \log_2 h$. Then there exists a finite simple bipartite graph $G$ on $n \le \max(h - 1, \lfloor e(H)/3 \rfloor)$ vertices with $TH \not\subseteq G$ and
\[
d(G) \ge 2^{-\lceil 3/\gamma \rceil - 5} e(H).
\]
If $H$ is connected, then for every integer $N \ge n$ there exists an $N$-vertex simple bipartite $TH$-free graph $G_N$ with $d(G_N) > 2^{-\lceil 3/\gamma \rceil - 6} e(H)$.

## Counting lemmas

The proof rests on two finite counting lemmas: the space-constraint lower bound on direct edges in a subdivision~\cite{Jung1970,ImEtAl2025,KimEtAl2026}, and a pigeonhole count over fixed-edge-count subgraphs of $K_{a,a}$.

**Lemma.** 
Let $H$ be a simple graph on $h = |V(H)|$ vertices with $m = e(H)$ edges, and let $G$ be a simple graph on $n \ge h$ vertices. If $TH \subseteq G$, then there exists an injection $f : V(H) \to V(G)$ such that the set of directly realized edges
\[
A_f(G) = \bigl\{ \{u,v\} \in E(H) : \{f(u), f(v)\} \in E(G) \bigr\}
\]
satisfies $|A_f(G)| \ge m - n + h$.

**Proof.** 
Let $TH \subseteq G$ be witnessed by an injection $f : V(H) \to V(G)$ and paths $\{P_e : e \in E(H)\}$. For every non-direct edge $e = \{u,v\} \in E(H) \setminus A_f(G)$, we have $f(u) \ne f(v)$ and $\{f(u), f(v)\} \notin E(G)$, so $P_e$ has length at least $2$ and $|\Int(P_e)| \ge 1$. Since the sets $\Int(P_e)$ are pairwise disjoint subsets of $V(G) \setminus f(V(H))$ and $|f(V(H))| = h$,
\[
m - |A_f(G)| = |E(H) \setminus A_f(G)| \le \sum_{e \in E(H) \setminus A_f(G)} |\Int(P_e)| \le |V(G) \setminus f(V(H))| = n - h,
\]
giving $|A_f(G)| \ge m - n + h$.

Inside $K_{a,a}$, any fixed $k$-set of edges belongs to at most a $(M/a^2)^k$-fraction of all $M$-edge subgraphs, so a union bound over injections $f$ and $k$-subsets of $E(H)$ produces a $TH$-free bipartite graph of exact average degree $M/a$.

**Lemma.** 
Let $H$ be a simple graph on $h = |V(H)| \ge 2$ vertices with $m = e(H)$ edges, and let $a, k, M$ be positive integers satisfying
\[
2a \ge h, \qquad k \le m - 2a + h, \qquad k \le M \le a^2,
\]
and
\begin{equation}
h^h \, 2^{2a} \binom{m}{k} M^k \le (a^2)^k.
\end{equation}
Then there exists a simple bipartite graph $G \subseteq K_{a,a}$ on $2a$ vertices with $e(G) = M$ (and hence $d(G) = M/a$) such that $TH \not\subseteq G$.

**Proof.** 
Fix disjoint parts $A, B$ with $|A| = |B| = a$, put $V = A \sqcup B$ and $E_0 = E(K_{a,a})$ ($|E_0| = a^2$), and let $\mathcal{G} = \{E \subseteq E_0 : |E| = M\}$ be the family of all $M$-edge spanning subgraphs of $K_{a,a}$, so $|\mathcal{G}| = \binom{a^2}{M} \ge 1$. Each $G \in \mathcal{G}$ is bipartite on $2a$ vertices with $e(G) = M$ and $d(G) = 2M/(2a) = M/a$.

For any $k$-element subset $F \subseteq E_0$, removing $F$ bijects $\{G \in \mathcal{G} : F \subseteq E(G)\}$ onto the $(M - k)$-element subsets of $E_0 \setminus F$, so its size is $\binom{a^2 - k}{M - k}$. Using $k \le M \le a^2$, we have $(M - i)/(a^2 - i) \le M/a^2$ for every $0 \le i < k$, and hence
\begin{equation}
\frac{\binom{a^2 - k}{M - k}}{\binom{a^2}{M}} = \prod_{i=0}^{k-1} \frac{M - i}{a^2 - i} \le \left(\frac{M}{a^2}\right)^k.
\end{equation}
For any $k$-set $F \subseteq \binom{V}{2}$ not contained in $E_0$, no graph in $\mathcal{G}$ contains $F$, so~(eq:hypergeom) bounds the fraction of graphs in $\mathcal{G}$ containing $F$ in all cases.

Let $\mathcal{B} = \{G \in \mathcal{G} : TH \subseteq G\}$, and note that $k \le m - (2a - h) \le m$. By Lemma~(lem:direct-edges), every $G \in \mathcal{B}$ admits an injection $f \in \Inj(V(H), V)$ with $|A_f(G)| \ge m - 2a + h \ge k$; picking a $k$-subset $S \subseteq A_f(G)$ yields a $k$-element edge set $f(S) = \{\{f(u), f(v)\} : \{u,v\} \in S\} \subseteq E(G)$ (with $|f(S)| = k$ by injectivity of $f$). Because $h \ge 2$, we have $h! < h^h$ strictly and $\binom{2a}{h} \le 2^{2a}$, so
\[
|\Inj(V(H), V)| = h! \binom{2a}{h} < h^h \, 2^{2a}.
\]
Summing~(eq:hypergeom) over all $f \in \Inj(V(H), V)$ and all $S \in \binom{E(H)}{k}$ (noting that $\binom{m}{k} \ge 1$ and $(M/a^2)^k > 0$), and then applying~(eq:pigeonhole), we obtain
\[
\frac{|\mathcal{B}|}{|\mathcal{G}|} \le |\Inj(V(H), V)| \binom{m}{k} \left(\frac{M}{a^2}\right)^k < h^h \, 2^{2a} \binom{m}{k} \left(\frac{M}{a^2}\right)^k \le 1.
\]
Hence $|\mathcal{B}| < |\mathcal{G}|$, and any $G \in \mathcal{G} \setminus \mathcal{B}$ satisfies $TH \not\subseteq G$.

## Proofs of the main results

**Proof (Proof of Theorem~(thm:master)).** 
For part~(1), since $h \ge 3$, (eq:power-threshold) implies $2^{2rm} \ge 3^9 > 1$, so $m \ge 1$. Also $D = 2^{r+2} \ge 8$ and $2^{-(r+5)} = 1/(8D)$.

First suppose $3m \le 8Dh$, so $n = h - 1$. Take $G = K_{u,v}$ with $u = \lceil (h-1)/2 \rceil$ and $v = \lfloor (h-1)/2 \rfloor$. Then $G$ is simple and bipartite on $h - 1 < h$ vertices, so no injection $V(H) \to V(G)$ exists and $TH \not\subseteq G$. Checking parity for $h \ge 3$ shows $d(G) = 2uv/(h-1) \ge h/3$: if $h = 2t + 1$ ($t \ge 1$), then $d(G) = t = (h-1)/2 \ge h/3$; if $h = 2t + 2$ ($t \ge 1$), then $6t(t+1) - (2t+1)(2t+2) = 2(t^2 - 1) \ge 0$, so again $d(G) \ge h/3$. Together with $3m \le 8Dh$, this gives $d(G) \ge h/3 \ge m/(8D) = 2^{-(r+5)} e(H)$.

Now suppose $3m > 8Dh$, so $n = 2\lfloor m/6 \rfloor$. Because $H$ is simple, $2m \le h(h-1) < h^2$, whence $16Dh < 6m < 3h^2$. This forces $h > 16D/3 > 5D \ge 40$, so $6m > 16Dh > 80D^2$ and $m > 13D^2$. Set
\[
a = \lfloor m/6 \rfloor, \qquad n = 2a, \qquad k = m - 2a + h, \qquad M = \lfloor a^2 / D \rfloor,
\]
and write $m = 6a + s$ with $s \in \{0, 1, 2, 3, 4, 5\}$. We verify the hypotheses of Lemma~(lem:pigeonhole) together with the average-degree bound.

Since $D \ge 8$, we have $6a = m - s > 13D^2 - 5 > 12D^2$, so $a > 2D^2 \ge 16D \ge 128$. Also $18a = 3m - 3s > 8Dh - 15 \ge 64h - 15 > 9h$, giving $2a > h$ and $1 \le h < k < m$. By integer division, $DM \le a^2$ and $DM > a^2 - D$. Since $a > 128 > s$, we have $m = 6a + s < 7a$, and $a^2 > 32D^3 > 8D$, so
\[
8DM > 8(a^2 - D) > 7a^2 > ma.
\]
Because $a > 16D > 8D$, this single inequality yields both
\[
\frac{M}{a} > \frac{m}{8D} = 2^{-(r+5)} e(H) \qquad \text{and} \qquad k < m < \frac{ma}{8D} < M \le a^2.
\]
Finally, using $\binom{m}{k} \le 2^m$, $6a \le m$ (so $3(2a + m) = 6a + 3m \le 4m$), and~(eq:power-threshold), we bound the cube of $h^h 2^{2a} \binom{m}{k}$:
\[
\left(h^h \, 2^{2a} \binom{m}{k}\right)^3 \le h^{3h} \, 2^{3(2a + m)} \le 2^{2rm + 4m} = \bigl(2^{r+2}\bigr)^{2m} = D^{2m}.
\]
Since $6a \le m$ and $h \ge 3$, we also have $3k = 3m - 6a + 3h \ge 2m + 3h > 2m$, whence $D^{2m} < D^{3k} = (D^k)^3$. Taking cube roots gives $h^h 2^{2a} \binom{m}{k} < D^k$, and multiplying by $M^k$ via $DM \le a^2$ yields
\[
h^h \, 2^{2a} \binom{m}{k} M^k < (DM)^k \le (a^2)^k.
\]
Lemma~(lem:pigeonhole) therefore produces a simple bipartite graph $G \subseteq K_{a,a}$ on $n = 2a$ vertices with $TH \not\subseteq G$ and $d(G) = M/a > 2^{-(r+5)} e(H)$.

For part~(2), assume $H$ is connected, let $G$ be the $n$-vertex bipartite $TH$-free graph from part~(1), and fix $N \ge n$. Write $N = qn + s$ with integers $q = \lfloor N/n \rfloor \ge 1$ and $0 \le s < n$, and let $G_N$ be the disjoint union of $q$ copies of $G$ together with $s$ isolated vertices. Then $G_N$ is simple and bipartite on $N$ vertices. Since $H$ is connected, any copy of $TH$ is connected and would lie in a single connected component of $G_N$; every component is either an isolated vertex (with $1 < h$ vertices) or a subgraph of $G$ (which is $TH$-free), so $TH \not\subseteq G_N$. Finally, $N = qn + s < (q+1)n \le 2qn$ implies $qn/N > 1/2$, so
\[
d(G_N) = \frac{2q\,e(G)}{N} = \frac{qn}{N}\, d(G) > \frac{1}{2}\, d(G) \ge 2^{-(r+6)} e(H). \qedhere
\]

**Proof (Proof of Corollary~(cor:hypercube)).** 
Fix an integer $d \ge 2$. The hypercube $Q_d$ is connected and simple with $h = 2^d \ge 4$ vertices and $m = e(Q_d) = d 2^{d-1}$ edges. Taking $r = 3$ (so $D = 2^5 = 32$, and $3m \le 8Dh$ holds precisely when $3d \le 512$, i.e., $d \le 170$), we have the exact identity
\[
h^{3h} = (2^d)^{3 \cdot 2^d} = 2^{3d 2^d} = 2^{6 \cdot d 2^{d-1}} = 2^{2rm}.
\]
Theorem~(thm:master) yields a simple bipartite $TQ_d$-free graph $G_d$ on $n(d)$ vertices with $d(G_d) \ge 2^{-8} e(Q_d) = \frac{1}{512} d 2^d$, and for every $N \ge n(d)$ an $N$-vertex simple bipartite $TQ_d$-free graph $G_{d,N}$ with $d(G_{d,N}) > 2^{-9} e(Q_d) = \frac{1}{1024} d 2^d$.

If a function $q : \N \to \R$ satisfied $q(d) = o(d 2^d)$, there would exist $d_0 \in \N$ such that $q(d) < \frac{1}{512} d 2^d$ for all $d \ge d_0$; taking $d = \max(d_0, 2)$ then gives $d(G_d) \ge \frac{1}{512} d 2^d > q(d)$ while $TQ_d \not\subseteq G_d$, a contradiction.

**Proof (Proof of Corollary~(cor:log-density)).** 
Set $r = \lceil 3/\gamma \rceil \in \N$, so $r \gamma \ge 3$. Since $m = e(H) = \frac{1}{2} h\, d(H) \ge \frac{\gamma}{2} h \log_2 h$, we have $2rm \ge r\gamma\, h \log_2 h \ge 3h \log_2 h$, whence $h^{3h} = 2^{3h \log_2 h} \le 2^{2rm}$. Because $2\lfloor m/6 \rfloor \le \lfloor m/3 \rfloor$, Theorem~(thm:master) immediately gives the stated bipartite $TH$-free graphs $G$ and $G_N$.

**Remark.** 
In Theorem~1.4 and Problem~C of~\cite{KimEtAl2026}, the parameter $c = c(\varepsilon)$ is chosen after $\varepsilon > 0$, where $c \log h$ bounds the component size in $(\alpha e(H), c \log h)$-biseparability (Theorem~1.4) and the maximum degree $\Delta(H)$ (Problem~C). For $t = \lfloor \frac{1}{2} c \log h \rfloor$ (so $2t \le c \log h$, with $2t = \lfloor c \log h \rfloor$ whenever the floor is even) and large $h$ divisible by $2t$, a disjoint union of copies of $K_{t,t}$ is $(0, c \log h)$-biseparable and $0$-almost-bipartite with $d(H) = \Delta(H) = t = \Theta(c \log h)$; applying Corollary~(cor:log-density) therefore shows that $c(\varepsilon)$ must decay at least as fast as $c(\varepsilon) = O(1/\log(1/\varepsilon))$ as $\varepsilon \to 0$. In particular, in Corollary~1.5 of~\cite{KimEtAl2026} for the bipartite stochastic block model $\mathbb{G}(h, p; c\log h, \frac{1}{2})$ (which requires $|V(G)| > h$), taking $p \ll c(\log h)/h$ gives $d(H) = \Theta(c \log h)$ and $e(H) = \Theta(c h \log h)$ asymptotically almost surely; for fixed $c > 0$ and large $h$, we have $3e(H) > 8Dh$ (with $r = \lceil 3/\gamma \rceil$ and $D = 2^{r+2}$ as in Theorem~(thm:master) and Corollary~(cor:log-density)), so Theorem~(thm:master) produces a $TH$-free graph $G$ on $|V(G)| = 2\lfloor e(H)/6 \rfloor = \Theta(c h \log h) > h$ vertices with $d(G) \ge 2^{-(r+5)} e(H)$, showing that $c$ must depend on $\varepsilon$ rather than being quantified universally before $\varepsilon$.

## Verification and Acknowledgments

The language model Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.25031499>. The formalization is independently verified and registered in the Palomar Registry (`PALOMAR-2026-12-18-000091`, <https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000091&version=1>).

## References

- **[BollobasThomason1996]** B.~Bollob\'as and A.~Thomason, *Highly linked graphs*, Combinatorica **16** (1996), no.~3, 313--320, [doi:10.1007/BF01261316](https://doi.org/10.1007/BF01261316).

- **[HendreyNorinWood2022]** K.~Hendrey, S.~Norin, and D.~R.~Wood, *Extremal functions for sparse minors*, Adv.\ Comb.\ **2022**, Paper No.~5, 43~pp., arXiv:2107.08658, [doi:10.19086/aic.2022.5](https://doi.org/10.19086/aic.2022.5).

- **[ImEtAl2025]** S.~Im, J.~Kim, Y.~Kim, and H.~Liu, *Crux, space constraints and subdivisions*, J.~Combin.\ Theory Ser.~B **170** (2025), 82--127, arXiv:2207.06653, [doi:10.1016/j.jctb.2024.08.005](https://doi.org/10.1016/j.jctb.2024.08.005).

- **[Jung1970]** H.~A.~Jung, *Eine Verallgemeinerung des $n$-fachen Zusammenhangs f\"ur Graphen*, Math.\ Ann.\ **187** (1970), 95--103, [doi:10.1007/BF01350174](https://doi.org/10.1007/BF01350174).

- **[KimEtAl2026]** J.~Kim, H.~Liu, Y.~Tang, G.~Wang, D.~Yang, and F.~Yang, *Extremal density for subdivisions with length or sparsity constraints*, J.~Combin.\ Theory Ser.~B **177** (2026), 67--104, arXiv:2401.15403, [doi:10.1016/j.jctb.2025.11.001](https://doi.org/10.1016/j.jctb.2025.11.001).

- **[Mader1972]** W.~Mader, *Existenz $n$-fach zusammenh\"angender Teilgraphen in Graphen gen\"ugend gro\ss er Kantendichte*, Abh.\ Math.\ Sem.\ Univ.\ Hamburg **37** (1972), 86--97, [doi:10.1007/BF02993903](https://doi.org/10.1007/BF02993903).

- **[Riordan2000]** O.~Riordan, *Spanning subgraphs of random graphs*, Combin.\ Probab.\ Comput.\ **9** (2000), no.~2, 125--148, [doi:10.1017/S0963548399004150](https://doi.org/10.1017/S0963548399004150).

- **[ThomasWollan2005]** R.~Thomas and P.~Wollan, *An improved linear edge bound for graph linkages*, European J.~Combin.\ **26** (2005), no.~3--4, 309--324, [doi:10.1016/j.ejc.2004.02.013](https://doi.org/10.1016/j.ejc.2004.02.013).
