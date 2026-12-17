# Clique transversals from order 71 in K₄-free graphs

**Carlos Ibáñez Sánchez · Casibus Perplexis**

Research note on Erdős problem 151 · 17 December 2026 · Version 4

**Abstract.** Let H(n) denote the minimum independence number of a triangle-free graph on n vertices. We prove that every K₄-free graph of order n ≥ 71 has a set of at most n − min{H(n), 14} vertices meeting all maximal cliques of size at least two. The result gives the proposed bound n − H(n) for n = 71, 72 and 73. The main step constructs fourteen free vertices in the edge-Ramsey case, using a local selection lemma on 41 vertices with up to five prescribed edges. A Lean 4 proof makes the three numerical Ramsey bounds explicit. The finite-order corollary uses a further, independently checked example of Kolodyazhny.

## Scope and precedents

The question in [Erdős problem 151](https://www.erdosproblems.com/151) concerns arbitrary finite graphs. We restrict attention to graphs without a clique of size four. The proof does not address every order even in that class. In particular, the lower bound on the number of free vertices stops at fourteen when H(n) exceeds fourteen.

The starting points are the [colouring reduction](https://www.erdosproblemaday.com/problem/151), the [discussion of small orders](https://github.com/lefttosolve2/open-math-agents/pull/17717) and the arguments of Exten298 in [the public thread on problem 151](https://github.com/lefttosolve2/open-math-agents/pull/20460). In particular, the red projection with lone edges, pentagon labels, the use of stars and the strategy of avoiding marked edges have precedents. Exten298 gave [an order-73 argument](https://github.com/lefttosolve2/open-math-agents/pull/20460#issuecomment-7251305789), a [two-mark result](https://github.com/lefttosolve2/open-math-agents/pull/20460#issuecomment-7253150116) and [an analysis of remaining cases at 72](https://github.com/lefttosolve2/open-math-agents/pull/20460#issuecomment-7257415022). The bound for 73 is included for comparison.

The proposed improvement is the threshold 71 in the edge-Ramsey branch and the treatment of up to five locally colourable marks on at most eight endpoints. Its effect on the original inequality at 71 and 72 depends on H. Earlier work on the [thirteen-vertex branch](https://github.com/lefttosolve2/open-math-agents/pull/294047) already covers the relevant orders if H(n) = 13. Further results consider [triangle-free subsets](https://github.com/lefttosolve2/open-math-agents/pull/215332) and [restrictions on lone edges](https://github.com/lefttosolve2/open-math-agents/pull/301045). The theorem here allows lone edges without a separate restriction. These comparisons concern published statements and public work in progress. We claim no absolute priority.

For another way to quantify the bound, let F(14) be the least order above which, including that order, every K₄-free graph has fourteen free vertices. Triangle-free graphs show F(14) ≥ R(3,14), since every edge in them is lone. Part I gives F(14) ≤ max{71, R(3,14)}. The [known lower bound of 67](https://www.ramseygraphs.org/cell/3/14) therefore puts the gap at most four. The two thresholds agree if R(3,14) ≥ 71. This consequence does not evaluate R(3,14).

## Guide to the proof

Part I gives the global argument. Its Section 3 uses two selection lemmas, proved independently of the global conclusion in Parts II and III. Part II reduces targets of ten, eight and six vertices to the three Ramsey inputs. Part III shows how to keep a large enough set for Part II when three leaves of a star have been chosen. Section and equation numbers are local to each part. Part IV records the inputs and the scope of the formal verification.

## Part I. From the three-leaf bound to a clique transversal

### 1. Statement and reduction

All graphs are finite and simple. A clique is maximal if no larger clique contains it. Write τ(G) for the minimum size of a vertex set meeting every maximal clique of G of size at least two. Call a vertex set *free* if it contains no such clique in its entirety, and let β(G) be the largest size of a free set. Taking complements gives

    τ(G) = |V(G)| − β(G).

In a K₄-free graph the maximal cliques of size at least two are the triangles and the *lone* edges, meaning the edges that lie in no triangle of G. In particular, a set is free precisely when it spans no triangle and no lone edge. Whether an edge is lone is always determined in the original graph G.

Let H(n) be the largest integer k such that every triangle-free graph on n vertices has an independent set of at least k vertices.

**Theorem.** Let G be a K₄-free graph on n ≥ 71 vertices. If every red–blue edge colouring of G contains a monochromatic triangle, then β(G) ≥ 14. In general,

    β(G) ≥ min{H(n), 14}
    τ(G) ≤ n − min{H(n), 14}.

The proof uses the ten-vertex lemma with three numerical inputs. Here R(3, k) ≤ r means that every triangle-free graph on r vertices contains an independent set of at least k vertices. The bounds used are

    R(3, 6) ≤ 18,     R(3, 8) ≤ 28,     R(3, 10) ≤ 41.

We first reduce the general statement to the first assertion. Suppose G admits a red–blue edge colouring with no monochromatic triangle. On the same vertex set form a graph whose edges are all red edges together with all lone edges of G. It is triangle-free, since any triangle in it would be a red triangle of G. Every independent set in this graph avoids lone edges and contains no triangle of G, because each triangle of G has a red edge. Hence β(G) ≥ H(n).

For the rest of the proof suppose that every red–blue edge colouring of G has a monochromatic triangle and, towards a contradiction, that G has no free set of size fourteen. Every open neighbourhood in G is free, since a clique contained in it can be enlarged by the centre. Thus

    Δ(G) ≤ 13.

### 2. A minimal subgraph and its links

Choose a spanning subgraph F of G, minimal under edge deletion subject to having a monochromatic triangle in every red–blue edge colouring. Its edge set is nonempty. Call a vertex *active* if it is incident with an edge of F. For each active vertex v write

    Lᵥ = F[N_F(v)].

This graph, the link of v in F, is triangle-free by exclusion of K₄. We record three properties of F.

**Every active vertex has degree at least eight in F.** By minimality, deleting all edges at v leaves a graph with a colouring free of monochromatic triangles. If the vertices of Lᵥ split into two classes with at most one edge internal to the classes in total, this colouring extends to F. Give all edges from v to one class one colour and all edges to the other class the opposite colour. If an internal edge is present, assign its class the colour opposite to that edge.

Such a partition always exists in a triangle-free graph on at most seven vertices. If its maximum degree is at most two, alternate classes along its paths and cycles. There is room for at most one odd cycle, since each has length at least five. Otherwise choose a vertex w of maximum degree and put its independent neighbourhood in one class. The remaining class contains w and at most three other vertices, none adjacent to w. Two or more edges there require that w have degree three and that the three others induce a path. Move its middle vertex to the first class. Two of its at most three neighbours are the ends of the path, so at most one internal edge remains. The extension would contradict the choice of F.

**Every edge of F lies in at least two triangles of F.** Otherwise delete the edge, colour the remaining edges by minimality and restore it. At most one colour could complete a monochromatic triangle.

**F has at least as many triangles as edges.** For any graph K write e(K) for its number of edges and t(K) for its number of triangles. Associate one rational variable to each edge of F and impose an equation on each triangle requiring the sum of its three weights to be zero. If t(F) < e(F), there is a nonzero solution. Colour edges of positive weight red and those of negative weight blue. Every triangle with a nonzero weight has weights of both signs. The zero-weight edges form a proper subgraph of F, so minimality supplies a colouring of these edges with no monochromatic triangle. Together the two colourings contradict the defining property of F. Thus

    e(F) ≤ t(F).                                                     (1)

### 3. The constraint on a star

We use the consequence of the three-leaf lemma and the ten-vertex lemma in the following form. Under the properties established above, take any vertex v, any set J ⊆ N_F(v) independent in G, and any three distinct members of J forming a set D. Define

    c(v, y) = |N_G(v) ∩ N_G(y)|
    r(v, D) = |{y ∈ D ∣ c(v, y) ≥ 3}|.

If |J| + r(v, D) ≥ 7, those two lemmas give a free set of fourteen vertices in G. The assumption of a counterexample therefore implies

    |J| + r(v, D) ≤ 6.                                               (2)

The common neighbours in this test are counted in G. For an edge vx of F let q(vx) be the number of triangles of F containing vx. Then

    2 ≤ q(vx) = deg(x in Lᵥ) ≤ c(v, x).

Fix v and write L = Lᵥ. For a vertex x of L of degree m ≥ 4, take J to be its neighbourhood in L. The set J is independent even in G, since an edge between two members of J would form a K₄ with v and x. Let h count those y ∈ J whose degree in L is at least three. Choose three members of J including as many of these h vertices as possible. Each included vertex of degree at least three contributes to r(v, D), so (2) gives

    m + min{3, h} ≤ 6.

As m ≥ 4, this forces m ≤ 6 and h ≤ 6 − m. Every vertex of L has degree at least two. Hence a vertex of degree m ≥ 4 has at least

    m − (6 − m) = 2(m − 3)

neighbours of degree two.

### 4. Counting at both ends of an edge

Let n₂ be the number of vertices of degree two in L. Count the edges joining vertices of degree at least four to vertices of degree two. Each vertex of degree two accounts for at most two such edges. It follows that

    2 ∑ (d_L(x) − 3) ≤ 2n₂,                                         (3)

where the sum is over the vertices of degree at least four. The excess over three at these vertices is therefore at most the deficit at the vertices of degree two. Equivalently,

    2e(L) ≤ 3|V(L)|.

Sum over all active centres v. Each triangle of F contributes one edge to each of three links. Each edge of F gives a vertex in each of two links. Consequently

    6t(F) = ∑ᵥ 2e(Lᵥ) ≤ ∑ᵥ 3|V(Lᵥ)| = 6e(F).

By (1) equality holds throughout. Every link therefore attains equality in (3). In particular, every vertex of degree two in any link has both its neighbours of degree at least four. Otherwise the count of edges joining the two degree classes would be strictly less than 2n₂.

Consider a triangle containing an edge ab with q(ab) = 2. Applying the previous conclusion at a and at b shows that each of its other two edges has q-value at least four.

Now fix an edge vx with q(vx) = m ≥ 4. Among the m triangles vxy containing it, at least 2(m − 3) have q(vy) = 2 by the link at v. At least 2(m − 3) have q(xy) = 2 by the link at x. These two groups are disjoint, since no triangle can contain two edges of value two. Hence

    4(m − 3) ≤ m.

Thus m = 4, and the two groups exhaust all four triangles. Every edge of value at least four consequently has value four, and each triangle containing such an edge also has an edge of value two. Together with the preceding observation, this leaves just two possible triples of q-values, up to permutation,

    (2, 4, 4)     and     (3, 3, 3).

If any edge has value two or four, colour all edges of value two red and all edges of value four blue. The edges of value three form a proper subgraph of F. Colour it by minimality. By the two possible triples every triangle is now nonmonochromatic, a contradiction. We have proved that

    q(e) = 3 for every edge e of F.                                 (4)

### 5. The links have eight vertices

By (4), each link Lᵥ is cubic and hence has even order. Since every active vertex of F has degree at least eight, a link of order greater than eight would have at least ten vertices.

In that event consider the graph G[N_F(v)], which is triangle-free. It contains four independent vertices. Indeed, if any vertex has at least four neighbours, take four of them. Otherwise remove any vertex and its neighbours, leaving at least six vertices. A triangle-free graph on at least six vertices contains an independent triple. To see this, choose a vertex. If it has at least three neighbours, take three of them. Otherwise it has at least three other vertices as non-neighbours, two of which must be nonadjacent. These two and the chosen vertex form the triple. Adjoining the vertex removed before this argument gives the required independent set J of four in G[N_F(v)].

For any three members of J, (4) gives r(v, D) = 3. This contradicts (2). Therefore every active vertex has degree exactly eight in F.

Each cubic triangle-free link on eight vertices contains a four-cycle. To see this, start at a vertex p. Its three neighbours are independent. Each has two further neighbours, all outside the closed neighbourhood of p. If all six were distinct, the link would have at least ten vertices. A repeated vertex gives a four-cycle through p.

### 6. A second rank bound from a four-cycle

Choose a four-cycle a, b, c, d, a in the link of v. Call va, vb, vc, vd the *spokes* and ab, bc, cd, da the *sides*. We seek a red–blue edge colouring without a monochromatic triangle in which the four spokes alternate in this order.

Choose an edge-minimal subgraph K of F containing the four spokes and admitting no such colouring. This choice is possible since F has no colouring without a monochromatic triangle at all. The subgraph K may contain further edges at v. Write

    E = e(K),     T = t(K),     s = number of sides present in K.

Assign one rational variable w(e) to each edge of K. Impose the three equations

    w(va) + w(vb) = 0
    w(vb) + w(vc) = 0
    w(vc) + w(vd) = 0.

The four spoke weights are then t, −t, t, −t for some t. In addition require the sum of weights on every triangle of K to be zero, except for the s triangles consisting of a present side and its two spokes.

This system has only the zero solution. Suppose otherwise and colour all edges of nonzero weight according to sign as in Section 2. Every triangle subject to a zero-sum equation and containing a nonzero weight already has both colours.

- If t ≠ 0, the spoke colours alternate. The zero-weight edges form a proper subgraph of F, so they admit a colouring without a monochromatic triangle by minimality of F.
- If t = 0, the zero-weight edges include every spoke and form a proper subgraph of K. By minimality of K they admit a colouring without a monochromatic triangle in which the spokes alternate.

In either case all s exceptional triangles have two oppositely coloured spokes. The combined colouring contradicts the choice of K. Since the system with E variables and T − s + 3 equations has trivial kernel, we obtain

    E ≤ T − s + 3
    6(E − T) + 6s ≤ 18.                                              (5)

### 7. Counting the missing triangles

For a vertex u let T(u) be the number of triangles of K containing u. Define

    δ(u) = 3d_K(u) − 2T(u).

Each edge at u in K lies in exactly three triangles of F by (4). A triangle through u in K accounts for two such incidences, one on each of its two edges at u. Thus δ(u) counts pairs (e, C) in which e is a retained edge at u and C is a triangle of F containing e but absent from K. In particular δ(u) ≥ 0, and summing over vertices gives

    ∑ᵤ δ(u) = 6(E − T).                                               (6)

Every missing side destroys a triangle on two retained spokes at v. Distinct missing sides give distinct triangles. Hence

    δ(v) ≥ 2(4 − s).

Orient the four sides cyclically around a, b, c, d, a. For each missing side take its initial vertex u. These 4 − s vertices are distinct and different from v. At each such u the spoke uv belongs to K and the missing side does not. Partition the eight vertices of the link Lᵤ into those joined to u by edges retained in K and those whose edge to u is missing. Both parts are nonempty.

Every link edge crossing this partition contributes a distinct incidence counted by δ(u). Indeed, if xy is a link edge with ux retained and uy missing, the triangle uxy of F is missing from K and contributes at the retained edge ux. Let j be the size of the smaller part. The link is cubic, so the number of crossing edges is 3j minus twice the number of edges internal to that part. Triangle-freeness gives the following bounds.

| j | Maximum internal edges | Minimum crossing edges |
|---|---:|---:|
| 1 | 0 | 3 |
| 2 | 1 | 4 |
| 3 | 2 | 5 |
| 4 | 4 | 4 |

For the last row, a graph on four vertices with five or more edges necessarily contains a triangle. Thus δ(u) ≥ 3 for each selected initial vertex. Combining these contributions with those at v and using (6) gives

    6(E − T) + 6s ≥ 2(4 − s) + 3(4 − s) + 6s
                   = 20 + s > 18.

This contradicts (5), proving the theorem. ∎

### 8. The bound at orders 71, 72 and 73

**Corollary.** Given a triangle-free graph on 73 vertices with no independent set of size fifteen, every K₄-free graph G of order n ∈ {71, 72, 73} satisfies

    β(G) ≥ H(n)     and     τ(G) ≤ n − H(n).

Indeed, restricting the given graph to any n vertices preserves both properties, so H(n) ≤ 14. The theorem gives the result directly. This deduction requires only the upper bound on H(n). A numerical conclusion of the form τ(G) ≤ n − 14 for all such graphs at a given order would additionally require H(n) ≥ 14 at that order.

## Part II. Ten free vertices avoiding up to five marked edges

Let G be a finite simple K₄-free graph. An edge is **lone** if it belongs to no triangle of G. A set of vertices is **free** if it contains neither a triangle nor both ends of a lone edge. These are precisely the sets containing no maximal clique of G of size at least two. All tests for lone edges refer to G, even when we work inside a subset U.

A **mark** is an edge whose ends must not both be selected. A **valid colouring** of a subgraph assigns red or blue to each of its edges, makes every mark present in that subgraph red and has no monochromatic triangle.

**Lemma (Ten).** Let U contain at least 41 vertices. Suppose at most five edges of G[U] are marked, their set S of endpoints has size at most eight, and G[S] admits a valid colouring. Then U contains ten free vertices avoiding all the marks.

The only numerical inputs are [R(3,6) ≤ 18](https://www.ramseygraphs.org/cell/3/6), [R(3,8) ≤ 28](https://www.ramseygraphs.org/cell/3/8) and [R(3,10) ≤ 41](https://doi.org/10.37236/12936). The Lean argument takes these bounds as explicit hypotheses. Each bound R(3,t) ≤ r supplies an independent t-set in every triangle-free graph on at least r vertices. The proof reduces the target from ten to eight and then to six by setting aside two adjacent vertices at each step.

### 1. Colouring up to four marks

If there are at most four marks and no triangle has all three edges marked, G[S] admits a valid colouring. Label the vertices of S by positions on a pentagon with red sides and blue diagonals. It suffices to give adjacent vertices distinct labels and the ends of each mark consecutive labels. Colour each edge of G[S] by the colour of the pair of labels at its ends. Every triangle then uses three distinct labels, and neither colour contains a triangle on the pentagon since each forms a five-cycle.

We may pad to four marks by adding disjoint edges on fresh vertices with no other adjacencies and later restricting the colouring. In the following classification only marks count towards the shape of a component. To **merge** vertices is to give them one label after checking that they are nonadjacent in G. Once the marks reduce to disjoint paths on at most five positions in total, place the paths consecutively around the pentagon using distinct positions. Write Pᵢ for a path on i vertices.

- **Four disjoint edges, P₃ and two disjoint edges, or two copies of P₃.** Two disjoint edges can be made into P₃ by merging a nonadjacent pair across them, which exists since G is K₄-free. This reduces the first two cases to the third, with all four terminals still single vertices. Merge two nonadjacent terminals of different paths to obtain P₅. If every cross-pair of terminals is adjacent, at least one path has nonadjacent terminals, again by K₄-freeness. Merging them leaves one edge and P₃.
- **P₄ and one disjoint edge.** Write the path as abcd and the edge as uv. A missing edge between {a,d} and {u,v} allows a merge giving P₅. Otherwise, if ac or bd is missing, merge its ends to leave P₃ and an edge. In the remaining case a is adjacent to b,c,u,v. The edges between {b,c} and {u,v} form a matching, since two sharing an endpoint would form a triangle with bc or uv and hence a K₄ with a. Thus a perfect matching of missing pairs exists between the two sets. Merge its pairs so that uv coincides with bc.
- **A three-leaf star and a disjoint edge, or a three-leaf star with one edge subdivided.** Two neighbours of the degree-three centre are nonadjacent, since its neighbourhood is triangle-free. Merging them gives P₃ and an edge, or P₄, respectively.
- **A four-leaf star.** Its leaves induce a triangle-free graph on four vertices, hence a bipartite graph. Give the two parts the two labels flanking the centre's label.
- **A four-cycle or P₅.** The cycle has a missing diagonal, so merging its ends gives P₃. The path fits directly.

These cases exhaust the component sizes of a four-edge forest, together with the only possible cycle. This proves the colouring claim.

### 2. Two adjacent vertices in a minimal obstruction

For each target t, write N = |U| and assume N ≥ R(3,t), |S| ≤ 8 and G[S] validly colourable. Suppose no free t-set in U avoids the marks. Given a valid colouring of G[U], take the graph on U consisting of its red edges and all lone edges of G inside U. This graph is triangle-free because a triangle could use no lone edge and would therefore be all red. Ramsey's bound gives an independent t-set in this graph. It avoids every mark and every lone edge, and it is triangle-free in G since every triangle of G[U] has a red edge.

Thus G[U] admits no valid colouring. Choose a spanning subgraph F with as few edges as possible among those admitting no valid colouring. When edges are deleted, only marks still present must be red, but S always denotes the endpoints of the original marks in U.

Call a non-isolated vertex of F outside S **ordinary**. For any ordinary vertex v, its **link** L, the subgraph of F induced by the neighbours of v in F, is triangle-free. It cannot be partitioned into two classes with at most one internal edge in total. Indeed, colour F − v by minimality and give the edges from v one colour per class. If there is one internal edge, assign its class the opposite colour to that edge. This extends the colouring.

Every triangle-free graph on at most seven vertices has such a partition. At maximum degree at most two, alternate along paths and cycles, leaving at most one internal edge because there is room for at most one odd cycle. Otherwise choose a vertex w of maximum degree and put its independent neighbourhood in one class. The other class consists of w and at most three non-neighbours of w. It has at most one edge unless w has degree three and the three non-neighbours form a path. In that case move the middle vertex of the path to the first class. Its degree is at most three, so the move leaves at most one internal edge. Consequently every ordinary vertex has degree at least eight in F.

Every edge of F incident to an ordinary vertex belongs to at least two triangles of F. Otherwise delete it and colour by minimality. At most one colour is forbidden when restoring this unmarked edge.

There must be adjacent ordinary vertices x,y in F. If there are no ordinary vertices, all edges of F lie inside S, so restricting the colouring of G[S] colours all of F. Isolated vertices impose no condition. If ordinary vertices existed but were independent, each would be adjacent in F to all eight vertices of S by the degree bound. Then G[S] would be triangle-free by the exclusion of K₄, and the same would hold in F[S]. Colouring its edges red and all remaining edges blue would be valid.

Write N(v) for the neighbourhood of v in G[U], and N_F(v) for its neighbourhood in F. Put

    s = |N_F(x) ∩ N_F(y)|,     c = |N(x) ∩ N(y)| ≥ s ≥ 2,
    X = N_F(x) ∖ (N(y) ∪ {y}),     Y = N_F(y) ∖ (N(x) ∪ {x}).

The s common neighbours in F are independent, since an edge between two of them would give a K₄ with x and y. In the link of x, the complement of this independent class must contain at least two edges by the partition obstruction. The vertex y is isolated in that complement because every neighbour of y in the link belongs to the common class. The two edges therefore use at least three vertices besides y. This gives d_F(x) ≥ s+4, and similarly for y.

The sets X,Y are disjoint and each induces a triangle-free graph in G because it lies in a neighbourhood of G. In passing from N_F(x) to X we lose y and at most c other vertices, so |X| ≥ 8−1−c = 7−c. The same holds for Y. Every vertex of N_F(x) ∪ N_F(y) other than x,y lies in X, in Y or in N(x) ∩ N(y). The last set may contain additional vertices, so counting this union gives

    c + |X| + |Y| ≥ d_F(x) + d_F(y) − 2 − s ≥ 8 + (s+4) − 2 − s = 10.      (1)

### 3. Setting aside the pair

A mark is visible from v if both ends lie in N(v). For each v in {x,y}, choose an integer p(v) for which some set of at most p(v) vertices in N(v) meets every mark visible from v. Require also that p(v) be at most the number of these marks. We can always use the number of visible marks by choosing one endpoint per mark. Section 5 uses a sharper bound.

Every subset of N(v) is free, since its edges form triangles with v and a triangle inside N(v) would give a K₄. Deleting the chosen vertices from N(v) leaves a free set avoiding all marks. Under the assumption of failure its size is at most t−1, so |N(v)| ≤ t−1+p(v). In particular the degree bound at an ordinary centre gives p(v) ≥ 9−t. Write p = p(x)+p(y). No mark is visible from both x and y, since that would give a K₄. Of m marks at most m−p are **extra**, meaning visible from neither centre.

Choose A ⊆ X and B ⊆ Y. Remove N(x) ∪ N(y) from U except for A and B. This removes x and y as well. The remaining set R satisfies

    |R| = N − |N(x)| − |N(y)| + c + |A| + |B|
        ≥ N − 2(t−1) − p + c + |A| + |B|.                               (2)

Mark every edge inside A or inside B, including any previously marked edge there, and keep all extra marks still present. An old mark between A and B is invisible from both centres and is counted among the extra marks. Since R ∩ N(x) = A and R ∩ N(y) = B, any surviving mark visible from x or y is already among the internal edges. A free (t−2)-set in R avoiding these prescriptions extends by x,y. Neither centre is a marked endpoint. The only possible new edges are xy, edges from x to A and edges from y to B. By the definitions of X and Y these all belong to F and are incident to an ordinary vertex, so Section 2 places each in a triangle of G. No retained vertex sees both centres. The selected neighbours of each centre are independent by the new marks, so no triangle is added.

### 4. Six vertices from eighteen

Suppose N ≥ 18, there are at most four marks and no triangle has all three edges marked. Section 1 gives the local colouring and there are at most eight endpoints. If the target t = 6 failed, both centres from Section 2 would have degree at least eight in G[U]. Hence p(x),p(y) ≥ 8−5 = 3. This contradicts p ≤ m ≤ 4.

### 5. Eight vertices from twenty-eight

Suppose N ≥ 28 and the marks are all internal edges of two disjoint sets of size at most four, each inducing a triangle-free graph, with at most six marks in total. Call these sets blocks. Each is bipartite, since an odd cycle would need at least five vertices. Use pentagon labels 0,1 for the two parts of one block and 2,3 for the other. The labels of adjacent vertices in different blocks are automatically distinct.

Suppose the target t = 8 fails. There are at most eight marked endpoints, so Section 2 gives the pair x,y. For each block and each centre v, intersect the block with N(v). The smaller part of a bipartition of this intersection meets every visible mark of the block. Use as the contribution to p(v) the smaller of this part size and the number of visible marks of the block, since we can also choose one endpoint per mark. Summing over the blocks gives admissible values of p(v) for Section 3.

Each contribution is at most two. If it equals two, all four vertices of the block lie in that neighbourhood. Every mark of the block is then visible there, so none can be visible from the other centre. Otherwise, when both contributions are at most one, their sum is again at most two. The two blocks together give p ≤ 4. Both centres have degree at least eight, so |N(v)| ≤ 7+p(v) forces p(v) ≥ 1 for each. Thus 2 ≤ p ≤ 4.

For the choices below, any three vertices on one side contain a nonadjacent pair and have at most two edges. Any four have at most four edges by bipartiteness. Among any five, some four have at most three edges. Otherwise the five four-subsets count twenty edge incidences, impossible since every edge is counted three times. Among those four, some triple has at most one edge, since the four triples count at most six incidences.

In the table k[r] means k vertices spanning at most r edges. The two entries in a cell give the choices in X and Y, in either order. The bounds |X|, |Y| ≥ 7−c and (1) guarantee availability, including a nonempty side when c = 7.

| c | p = 2 | p = 3 | p = 4 |
|---|---|---|---|
| 2 | 2[0], 2[0] | 3[1], 2[0] | 3[1], 3[1] |
| 3 | 2[0], 2[0] | 2[0], 2[0] | 3[2], 2[0] |
| 4 | 2[0], 2[0] | 2[0], 2[0] | 2[0], 2[0] |
| 5 | 1[0], 1[0] | 1[0], 1[0] | 2[1], 1[0] |
| 6 | 1[0], 1[0] | 1[0], 1[0] | 1[0], 1[0] |
| 7 | 1[0], 0[0] | 1[0], 0[0] | 1[0], 0[0] |
| ≥ 8 | 0[0], 0[0] | 0[0], 0[0] | 0[0], 0[0] |

In every case c + |A| + |B| ≥ 4+p with at most p−2 new internal marks. By (2) at least 28−14−p+4+p = 18 vertices remain with at most (6−p)+(p−2) = 4 marks.

A triangle of marks would have two edges from the same family, either both old or both new. Since they share a vertex, both would lie in one block of that family. The third edge would complete a triangle of G inside that block, which is impossible. Section 4 supplies six free vertices, and Section 3 extends them to eight.

### 6. Ten vertices from forty-one

Apply Sections 2 and 3 under the hypotheses of Ten, assuming the target fails. Choose A and B as follows, using the same notation as in Section 5.

| c | Choices | Reason |
|---|---|---|
| 2 | 4[3], 4[3] | Each side has at least five vertices. |
| 3 | 4[4], 3[2] | Each side has at least four. Any four and any three suffice. |
| 4 | 3[2], 3[2] | Each side has at least three. |
| 5 | 3[2], 2[1] | Each side has at least two and together they have at least five by (1). |
| ≥ 6 | Take max(0, 10−c) vertices in total from X ∪ Y. | By (1) there are enough. Each side spans at most as many edges as vertices, so at most four edges are counted in total. Edges between the sides are ignored. |

Thus c + |A| + |B| ≥ 10 and the two new blocks carry at most six internal marks altogether. From R delete one endpoint of every surviving extra mark, costing at most 5−p vertices. By (2) at least

    41 − 18 − p + 10 − (5−p) = 28

vertices remain. Intersect A and B with this remaining set. Their internal edges are precisely the prescriptions still needed, so Section 5 gives eight free vertices avoiding them. Restoring x and y gives the required ten. ∎

## Part III. Three leaves and a residual set of at least 41 vertices

### 1. Statement

Let G be a finite simple K₄-free graph on n ≥ 71 vertices, with maximum degree at most 13. Let F be a spanning subgraph of G, minimal under edge deletion among graphs in which every red–blue edge colouring has a monochromatic triangle. We use two properties of this minimal subgraph established in Part I, Section 2. Each non-isolated vertex has degree at least eight in F, and every edge of F belongs to at least two triangles of F.

Write N(v) for the open neighbourhood in G and N[v] for the closed neighbourhood. Call an edge *lone* if it lies in no triangle of G. Throughout, this test uses the whole graph G, even when some vertices have been removed from consideration.

Fix a vertex v and an independent set J in G with J ⊆ N_F(v). Choose three distinct vertices x, y, z of J. Call them the leaves, and put D = {x, y, z}. For each i ∈ D define

    Tᵢ = N(v) ∩ N(i)
    cᵢ = |Tᵢ|
    εᵢ = 1 if cᵢ ≥ 3, and 0 otherwise
    σ  = ∑ (εᵢ for i ∈ D)

A set M of marked edges is *suitable* on U if it consists of at most five edges of G[U] with at most eight distinct endpoints, and the graph induced by those endpoints has a red–blue edge colouring with all marks red and no monochromatic triangle.

**Lemma (Supply).** Suppose that

    |J| + σ ≥ 7.

There is a set U of at least 41 vertices and a suitable set M of marked edges on U with the following properties.

1. U misses v and D, and every neighbour of v in U belongs to J.
2. For each leaf i, every edge from i to U is in a triangle of G.
3. For each leaf i, every edge of G between two vertices of N(i) ∩ U is marked.

The local colouring required by suitability concerns **all** edges induced by the marked endpoints, including any unmarked edges among them.

### 2. What one leaf can retain

For each leaf i define

    Eᵢ = N(i) ∖ N[v]
    Bᵢ = {w ∈ Eᵢ ∣ iw is in a triangle of G}.

We have

    cᵢ ≥ 2,      |Eᵢ| ≤ 12 − cᵢ,      |Bᵢ| ≥ 7 − cᵢ.                 (1)

Indeed, vi lies in at least two triangles of F. The neighbours of i in G split into v, the cᵢ common neighbours and Eᵢ. Of the at least eight neighbours of i in F, at most 1 + cᵢ fall outside Eᵢ, and every remaining one belongs to Bᵢ. As G is K₄-free, G[N(i)] is triangle-free. In particular, so is G[Bᵢ].

A *reserve* P for i is a subset of Bᵢ. Its exterior deletion set and adjusted cost are

    Aᵢ(P) = Eᵢ ∖ P
    kᵢ(P) = |Aᵢ(P)| + εᵢ.

All vertices of Aᵢ(P) will be removed. We shall mark the internal edges of P which survive the deletions for all three leaves. A vertex of P may therefore be lost through a deletion for another leaf.

**Two choices for a leaf.** Each leaf admits both of the following choices.

- For any specified vertex u there exists a reserve of adjusted cost at most seven inducing at most one edge. If the edge exists, neither endpoint equals u. The vertex u itself may be retained as an isolated vertex of the reserve.
- There exists a reserve of adjusted cost at most six which either induces at most two edges or consists of four vertices inducing a path.

For cᵢ ≥ 4, the choices follow from (1) and the absence of triangles in G[Bᵢ].

| cᵢ | Cost at most seven | Cost at most six |
|---|---|---|
| 4 | Two nonadjacent vertices | Any three vertices |
| 5 | One vertex | Any two vertices |
| 6 | Empty set | One vertex |
| ≥ 7 | Empty set | Empty set |

For cᵢ = 4 there are at least three vertices in Bᵢ, so a nonadjacent pair exists and any triple spans at most two edges.

Now suppose cᵢ ≤ 3. We first prove a consequence of minimality. If I ⊆ N_F(i) is independent in G, then the complement of I in N_F(i) spans at least two distinct edges of G. Otherwise delete all F-edges incident with i. Minimality supplies a red–blue colouring of the remaining F-edges with no monochromatic triangle. Colour the deleted edges according to the part containing their other endpoint, using one colour on I and the other on its complement. If the complement spans a single F-edge, choose its part's colour opposite to that edge's existing colour. Every triangle through i either uses two differently coloured edges at i or has its opposite edge in that complement and hence avoids being monochromatic. This contradicts the choice of F.

We claim that G[Bᵢ] cannot be complete bipartite, even allowing an empty part. Suppose its parts are L and R. Each t ∈ Tᵢ meets at most one part, since neighbours of t in both parts would form a triangle with t in G[N(i)]. The set Tᵢ is independent because vi is an edge and G is K₄-free. Also

    N_F(i) ⊆ {v} ∪ Tᵢ ∪ Bᵢ.

Within N_F(i) take I to consist of the vertices of L and those vertices of Tᵢ having no neighbour in L. This is independent. The complementary part is contained in the union of {v}, R and those vertices of Tᵢ meeting L. Its only possible edges run from v to vertices of Tᵢ meeting L. The consequence of minimality proved above forces two distinct such vertices. Exchanging L and R forces two more, disjoint from the first two. This contradicts cᵢ ≤ 3.

It follows that there are distinct vertices a, b, w in Bᵢ with ab an edge and w adjacent to neither endpoint. To see this, suppose no such triple exists. Choose p ∈ Bᵢ and split Bᵢ into the neighbours of p and its non-neighbours, including p itself in the latter class. The first class is independent by triangle-freeness. The second is independent because an edge there would have p isolated from both endpoints. Every q ≠ p in the second class meets every r in the first, since otherwise q would be isolated from the edge pr. This gives the excluded complete bipartite partition.

By (1) we may choose a fourth vertex d in Bᵢ. Exchange a and b if necessary so that db is absent, using triangle-freeness. The only possible edges on these four vertices are

    wd,  da,  ab.

If all three are present we have an induced path in that order. The triples {w, a, b} and {b, w, d} have respective possible edges ab and wd, which have disjoint endpoints. At least one of the triples thus meets the requirement for any specified u. For cᵢ = 2 or 3, (1) gives |Eᵢ| + εᵢ ≤ 10. Consequently the triples cost at most seven and the four vertices cost at most six. This proves both choices.

### 3. Covering the surviving edges

For reserves P, Q, R call an edge internal if some reserve contains both its endpoints. The reserves are *prepared* if, for every vertex set U, some suitable set of marks on U covers all internal edges with both endpoints in U. It suffices to mark all internal edges before specifying U and then restrict to the surviving edges. Restricting the colouring of the endpoint graph preserves its required properties.

We use the pentagon with vertex labels 0, 1, 2, 3, 4 in cyclic order. Give each edge between consecutive labels the colour red and each diagonal the colour blue. Both colour classes are cycles of length five. Thus a labelling in which adjacent vertices of G receive distinct labels and marked edges have consecutive labels gives the desired colouring. Indeed every triangle maps to three distinct labels and neither colour contains a triangle.

By the four-mark labelling fact proved in Section 1 of the ten-vertex lemma, any set of at most four marked edges containing no triangle in a K₄-free graph admits such a labelling on its endpoints. This covers the endpoint bound as well, since four edges have at most eight endpoints.

Each reserve lies in a single neighbourhood. Consequently no triangle of G can use two edges internal to the same reserve, as all three vertices would belong to that triangle-free neighbourhood. We now show that three particular combinations give prepared reserves. The numbers in each heading bound the numbers of edges internal to the individual reserves.

**Two, one, one.** Suppose P has at most two edges and Q at most one. We can specify a vertex u so that any third reserve R with at most one edge, avoiding u as an endpoint of that edge, gives prepared reserves. If the edge of Q exists and has exactly one endpoint outside P, take that endpoint for u. In all other cases u is arbitrary. A triangle of marked edges would need one edge from each reserve. The edge from Q would then share exactly one endpoint with the edge from P. Its other endpoint must be outside P, since otherwise all three vertices would be in P. The edge from R would have to meet that outside endpoint, contrary to its choice. The four-mark fact applies.

**Two, two, zero.** Suppose P and Q have at most two edges each and R is independent. A triangle among these at most four edges would have two edges from a single reserve, which is impossible. Again the four-mark fact applies.

**Three, one, one.** Suppose P induces a path on four vertices. Suppose Q and R have at most one edge each, and that both endpoints of each such edge lie outside P. The sets Q and R themselves may meet P. Give the vertices along the path the labels

    2, 3, 2, 3.

For the other edges use only 0, 1 and 4. If there is a single distinct edge, use 0 and 1. If there are two distinct edges sharing a vertex, give it 0 and give the other endpoints 1 and 4. If the edges are disjoint, some pair of endpoints from different edges is nonadjacent in G, since otherwise the four vertices would form a K₄. Give this pair 0 and their respective partners 1 and 4. If there are no other edges, the path labels suffice.

The two sets of labels are disjoint, so arbitrary additional edges between the two groups do not create a conflict. The induced path has no chord between equally labelled vertices. We obtain a suitable set of at most five marks on at most 4 + 4 = 8 endpoints. This proves preparedness in the third combination.

### 4. Choosing three reserves and counting common deletions

Our aim is to select prepared reserves Pᵢ for the three leaves such that

    A = ⋃ {Aᵢ(Pᵢ) ∣ i ∈ D}
    |A| + σ ≤ 20.                                                   (2)

The sum of the three adjusted costs bounds the left-hand side of (2). If a vertex occurs in two exterior deletion sets, we may subtract one from the sum. If it occurs in all three, we may subtract two. Removing a vertex from a reserve increases that reserve's adjusted cost by one.

Choose a reserve of cost at most six for each leaf by Section 2. If any one induces at most two edges, keep it as P. On the second leaf use the cost-seven choice with an arbitrary specified vertex, giving Q with at most one edge. The first combination in Section 3 now specifies u. Use the cost-seven choice on the third leaf for this u. These reserves are prepared and satisfy

    |A| + σ ≤ 6 + 7 + 7 = 20.

Otherwise, each chosen reserve is an induced path on four vertices. Fix these three paths. Apply the following tests in order. A common endpoint of all three paths is covered by the second test if the first test has not applied. The last test requires both failures. All remaining exterior points for a leaf are already counted in its own deletion set. Only intersections of these chosen paths need further analysis.

**A middle vertex shared by two paths.** Suppose a middle vertex w of one path lies anywhere on another path. Remove w from both. The first remaining triple has one edge and the second has at most two. Apply the first combination in Section 3 with the second triple as P and the first triple as Q. Choose the third leaf's reserve afresh at cost at most seven to meet the resulting avoidance requirement. Since w is in both of the first two deletion sets,

    |A| + σ ≤ 7 + 7 + 7 − 1 = 20.

**A vertex shared by all three paths.** If the preceding case does not apply and w belongs to all three paths, including the case of a common endpoint, remove w from each of the first two. Each remaining triple has at most two edges. In the third path keep two nonadjacent vertices missing w. For instance, one of the two alternating pairs along the path misses w. The second combination in Section 3 applies, and the same vertex w occurs in all three deletion sets. Hence

    |A| + σ ≤ 7 + 7 + 8 − 2 = 20.

**Only endpoints shared, with no vertex on all three paths.** Choose one path P to retain in full. If any two paths meet, take P to be the remaining path. The endpoint shared by the other two is outside P. If the paths are disjoint, any one can serve as P. In either case each of the other paths has an endpoint outside P, and both its middle vertices are outside P. Order each of these paths as a, b, c, d with a outside P. When they meet, choose the same shared endpoint for a on both paths. Retain the triple {a, b, d}. Its only edge is ab, both of whose endpoints lie outside P. The third combination in Section 3 applies even when these two exterior edges meet. We obtain

    |A| + σ ≤ 6 + 7 + 7 = 20.

These cases exhaust the possibilities and prove (2).

### 5. The residual set

In addition to A remove the set

    H = {v} ∪ D ∪ (N(v) ∖ J).

The three parts of H are disjoint. Since J ⊆ N(v) and the maximum degree is at most 13, we have

    |H| = 1 + 3 + |N(v)| − |J| ≤ 17 − |J|.

Put U = V(G) ∖ (H ∪ A). A vertex removed for any one leaf is removed for all three. The marks are restricted to pairs whose endpoints both survive. By (2) and the hypothesis of the lemma,

    |V(G) ∖ U| ≤ (17 − |J|) + (20 − σ)
                = 37 − (|J| + σ) ≤ 30.

Thus |U| ≥ 71 − 30 = 41. The definition of H gives the first property of U. For any leaf i, a neighbour w of i in U cannot be v. If it belonged to N(v) it would be in J, contradicting independence of J since i ∈ J. Thus w ∈ Eᵢ. Since w survived the deletion of Aᵢ(Pᵢ), it belongs to Pᵢ ⊆ Bᵢ. The edge iw therefore lies in a triangle of G. Finally, any edge between two such neighbours is internal to Pᵢ, so preparedness provides suitable marks on U covering it. This proves the lemma.

### 6. Consequence with the separate ten-vertex lemma

Call a set *free* if it spans neither a triangle nor a lone edge of G. The separate assertion `Ten` gives a free subset of U of size at least ten containing no pair of endpoints of a marked edge. Retain ten of these vertices and adjoin D. The leaves are independent, their incident edges into U are in triangles of G, and no two chosen neighbours of a leaf can be adjacent because their edge would be marked. The resulting thirteen vertices are free.

Adjoin v. Its neighbours in the enlarged set all lie in J, an independent set. Every edge from v to J belongs to F and hence is in a triangle of G. We have obtained fourteen free vertices. Consequently, assuming `Ten`, a graph with no free set of size fourteen must satisfy

    |J| + σ ≤ 6

for every such v, J and triple of leaves. This final implication explains the threshold in the statement of Supply.

## Part IV. Inputs and reproducibility

**Ramsey numbers.** The proof uses only the upper bounds indicated below. It does not depend on equality in any of them.

- R(3,6) ≤ 18. See S. P. Radziszowski, [Small Ramsey Numbers](https://doi.org/10.37236/21), and the [R(3,6) record](https://www.ramseygraphs.org/cell/3/6).
- R(3,8) ≤ 28. B. D. McKay and Zhang Ke Min, [The value of the Ramsey number R(3,8)](https://doi.org/10.1002/jgt.3190160111), Journal of Graph Theory 16 (1992), 99–105.
- R(3,10) ≤ 41. V. Angeltveit, [R(3,10) ≤ 41](https://arxiv.org/abs/2401.00392). This input is essential for the stated threshold. A bound of 42 would leave the argument one vertex short.

**The finite-order corollary.** M. Kolodyazhny, Graphs for R(3,14) and R(3,15) (2016), [Ramsey Graph Repository, record 3-15-73-1](https://www.ramseygraphs.org/graph/3-15-73-1). The supplied Python program checks the original graph6 ordering. It decodes the graph, checks the diagonal and symmetry, counts triangles and recursively counts independent sets by choosing their members in increasing order and retaining only common non-neighbours. Rows below 73 use initial segments of that ordering.

| Vertices | Triangles | Independent 14-sets | Independent 15-sets |
|---|---|---|---|
| 73 | 0 | 246,029 | 0 |
| 72 | 0 | 216,384 | 0 |
| 71 | 0 | 178,885 | 0 |

An example with independence number fourteen supplies an upper bound on the minimum H(n). It gives no matching lower bound on H(n).

**Formal scope.** The accompanying source uses Lean 4.37.0 and its standard library. The main declarations in `Final71.lean` are in namespace `Th14.Stage71`. The two intermediate assertions `Ten` and `Supply` of `Stage71.lean` are now proved. The three numerical inputs are the explicit arguments `Guarantee 18 6`, `Guarantee 28 8` and `Guarantee 41 10`. The last corollary additionally takes `¬ Guarantee 73 15`. Here `Guarantee r t` means that every triangle-free simple graph on r vertices has an independent set of at least t vertices. The external Ramsey results and the graph6 verification are outside the Lean derivation.

| Declaration | Mathematical content |
|---|---|
| `ten71` | Selection on 41 vertices with prescribed edges, Part II |
| `supply71` | Construction of the residual set and its marks, Part III |
| `force71` | Fourteen free vertices in the edge-Ramsey case |
| `uniform71` | The bound with min{H(n), 14} |
| `erdos71_73` | The finite-order bound n − H(n) |

The verification script builds 57 modules in a clean temporary directory with trust level zero and warnings treated as errors. It reports the standard axioms of propositional extensionality, classical choice and quotient soundness for these five declarations. Seventeen changes to assumptions or conclusions break the supplied proofs as expected. Such tests check sensitivity of this proof to those changes. They cannot establish that the stronger statements are false. Some modules and tests retain earlier routes for comparison. Their additional hypotheses are absent from the final signatures.

**Research process.** Carlos Ibáñez Sánchez directed the project at Casibus Perplexis. OpenAI Codex was used extensively to develop the argument, formalize it in Lean, run checks, compare sources and draft this text. Gemini and Claude were asked to look for errors in anonymized proof sketches. They were not given the role of refereeing the complete Lean source. No independent human peer review is claimed.
