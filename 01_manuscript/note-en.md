# A Quadratic Model with Strict Normal Crossings for an Explicit Toric Pencil

Juan Pablo Traverso Gianini · Research note · December 3, 2026

## Abstract

We identify the pointed germ on the original base and describe a smooth model for the quadratic base change of an explicit pencil on a four-dimensional toric variety. The model covers the entire quadratic family, including the locus on the exceptional chart where the sparse coefficient vanishes. Its scheme-theoretic central fiber is reduced and has strict normal crossings. The construction uses compatible local refinements on an affine cover and identifies their common faces with the scheme-theoretic overlaps. The component ideals descend from the central fiber itself.

## 1. The pencil

The degree of base change matters for this pencil because its exceptional chart contains a scalar sign quotient. We construct the quadratic model and identify the germ on the original base that motivates the degree-one question. Toroidal semistable reduction [2] supplies the framework of lattice refinements and monomial parameters. Here the fan, sparse section, and component equations are fixed explicitly.

Work over $\mathbb C$. In $N=\mathbb Z^4$, use the rays with generators
$$
\begin{array}{lll}
v_0=(1,0,0,0),&v_1=(1,1,0,0),&v_2=(1,0,1,0),\\
v_3=(1,1,1,2),&v_4=(-1,-1,-1,-1),&v_5=(-1,-1,0,-1),\\
v_6=(-1,0,-1,-1).
\end{array}
$$
The maximal cones, in order, have sets of ray indices
$$
0123,\ 0124,\ 1246,\ 2456,\ 0134,\ 1346,\
0234,\ 2345,\ 1236,\ 2356,\ 3456.
$$
Here a string lists the generators of one cone. Put $M=\operatorname{Hom}(N,\mathbb Z)$. The support of the sparse section in $M$, in order, is
$$
\begin{array}{lll}
m_0=(-1,0,0,0),&m_1=(3,0,0,-2),&m_2=(-1,4,0,-2),\\
m_3=(-1,0,0,2),&m_4=(-1,0,4,-2),&m_5=(3,-4,-4,2).
\end{array}
$$
For the $i$-th cone $\sigma_i$, write $a_i=-m_{j_i}$, where
$$
(j_0,\ldots,j_{10})=(0,3,3,3,4,4,2,2,5,5,1).
$$
In $\mathbb C[\sigma_i^\vee\cap M]$, set $A_i=\chi^{a_i}$ and $B_i=\sum_{j=0}^5\chi^{a_i+m_j}$. The pencil has local equation $A_i+tB_i=0$. The exponents belong to the indicated semigroups. On common faces the equations differ by the units from the Cartier shifts, so the local quotients glue over the original parameter $t$. Denote the resulting family by $Y\to\mathbb A^1_t$.

## 2. The model over the quadratic base

Let $Y^{(2)}=Y\times_{\mathbb A^1_t}\mathbb A^1_s$, with $t=s^2$.

On the ten unimodular cones order the coordinates $x_0,\ldots,x_3$ by the listed rays. If the rays are $v_{a_0},\ldots,v_{a_3}$, then $\chi^m=\prod_{j=0}^3 x_j^{\langle m,v_{a_j}\rangle}$. In these coordinates $A_i=x_0x_1x_2x_3$. Introduce a fifth coordinate for $s$ and an auxiliary coordinate for $B_i$. Use the following six characters in $\mathbb Z^5$, where $e_1,\ldots,e_5$ is the standard basis:
$$
(u_0,\ldots,u_5)=(e_1,e_2,e_3,-e_1-e_2-e_3+2e_4+e_5,e_4,e_5).
$$
They satisfy $u_0+u_1+u_2+u_3=2u_4+u_5$. The following ray and cone lists give the same refinement for each smooth sector. Each letter denotes a primitive column vector.
$$
\begin{array}{lll}
A=(1,0,0,0,1) & B=(2,0,0,1,0) & C=(1,1,0,1,0) \\
D=(1,0,1,1,0) & E=(1,0,0,1,0) & F=(0,2,0,1,0) \\
G=(0,1,1,1,0) & H=(0,1,0,1,0) & I=(0,0,2,1,0) \\
J=(0,0,1,1,0) & K=(0,0,0,1,0) & L=(0,1,0,0,1) \\
M=(0,0,1,0,1) & N=(0,0,0,0,1)
\end{array}
$$

The five letters in each word give the ordered columns of one cone.
$$
\begin{array}{lllll}
\mathrm{ABCDE} & \mathrm{AFCGH} & \mathrm{AIDGJ} & \mathrm{AKEHJ} & \mathrm{ACJDE} \\
\mathrm{ACJEH} & \mathrm{ACJHG} & \mathrm{ACJGD} & \mathrm{AJHKL} & \mathrm{AGFHL} \\
\mathrm{AGJHL} & \mathrm{AGIJL} & \mathrm{ALMKN} & \mathrm{ALJKM} & \mathrm{ALJIM}
\end{array}
$$

For a word $r_1\cdots r_5$, put $p_j=\prod_{\ell=1}^5z_\ell^{\langle u_j,r_\ell\rangle}$. All six monomials have nonnegative exponents. The chart and its map to the quadratic family are
$$
\operatorname{Spec}\mathbb C[z_1,\ldots,z_5]/(p_5-B_i(p_0,p_1,p_2,-p_3)),
\qquad (x_0,x_1,x_2,x_3,s)=(p_0,p_1,p_2,-p_3,p_4).
$$
Indeed $p_0p_1p_2p_3=p_4^2p_5$, so the minus sign gives the required pencil equation. On a common face, invert the coordinates of rays outside that face and identify equal lattice characters. This glues the fifteen charts over each original smooth sector. The Rees presentations used for sectors 1 and 4 are identified with these graph charts in the formal construction.

For the exceptional sector restrict to $D(B_0)$. In the notation of Section 4 the ring is $S[B^{-1}]$, and $s^2=uq$ with $u=-B^{-1}$. Adjoin a unit $w$ satisfying $w^2=u$ and write $h=s/w$, so $h^2=q$. In sign-quotient exponent coordinates let $L=\{a\in\mathbb Z^4:\sum a_i\text{ is even}\}$, $\delta=(1,1,1,1)/2$, and $L'=L+\mathbb Z\delta$. The additional character $\chi^\delta$ is $h$. In the dual of $L'$ take the rays
$$
V_i=2e_i,\qquad M_{ij}=e_i+e_j,\qquad b=(1,1,1,1)/2
$$
where the $e_i$ now denote the four coordinate vectors. The sixteen maximal cones are the twelve $\langle V_i,M_{ij},M_{ik},b\rangle$ for distinct $i,j,k$ with $j<k$, and the four $\langle M_{ij},M_{ik},M_{jk},b\rangle$ for $i<j<k$. For each cone $\tau$, form the algebra
$$
T_\tau=\mathbb C[\tau^\vee\cap L'][B^{-1}][w]/(w^2+B^{-1}).
$$
Here even monomials, including $B$, enter through $L\subset L'$. The exceptional chart is $\operatorname{Spec}(T_\tau^{\iota})$, where $\iota(w)=-w$ and $\iota(\chi^m)=(-1)^{[m]}\chi^m$ for the parity class $[m]\in L'/L$. The invariant parameter is $s=w\chi^\delta$. Common faces again give localizations, and the action restricts to them.

Finally glue the eleven sector schemes on the inverse images of their original common-face opens, restricting the exceptional member to $D(B)$. Across sectors the identifications transport the same original characters, the Cartier change of trivialization and the parameter $s$. Equivalently they extend the identity in the common torus coordinates on the face charts. The inverse maps agree on triple intersections. This gluing defines $X$ before one asserts smoothness, coverage, or any property of its fiber.

### Theorem 2.1

The explicit model $X$ obtained by gluing the exceptional sector and the ten other sector models admits a map $X\to Y^{(2)}$ over $\mathbb A^1_s$. This map is surjective on points, including points of $Y^{(2)}$ over $B_0=0$ in the chart $\sigma_0$. The scheme $X$ is smooth over $\mathbb C$. Its scheme-theoretic fiber at $s=0$ is reduced and has strict normal crossings. Each component through a point is represented by a unique local branch there, and its localized ideal is generated by the corresponding local equation.

The construction also factors through the normalization of $Y^{(2)}$. The normalization map is integral. The sector comparisons preserve the original parameter square, and the overlaps used for gluing are actual fiber products.

## 3. Coverage and the central fiber

The sector calculation produces comparisons over the literal quadratic equations $A_i+s^2B_i=0$. The gluing uses the comparisons on the full pairwise intersections and their compatibility on triple intersections. Coverage of the target includes the part of the exceptional chart where $B_0$ vanishes. The argument puts those target points into the other sector opens. Smoothness here is a property of the constructed total space $X$ over $\mathbb C$.

For the fiber, the quotient by the local product equation is compared with the pullback along $s=0$ on each chart. The exact local regularity and normal-crossing computations apply on that cover. The component ideals come from the irreducible components of the actual fiber. Their intersection is the fiber ideal. In a neighborhood of a point in a component, the localized ideal agrees with the appropriate local factor ideal. This is the step that identifies the local normal-crossing branches with the global components.

The theorem establishes surjectivity, smoothness of the source, and the stated fiber properties. Properness or birationality of the map to the quadratic family, and an isomorphism over the punctured base, would each require an additional assertion.

## 4. The pointed germ on the original base

Let $S=\mathbb C[x_0,x_1,x_2,x_3]^{\{\pm1\}}$, where the nontrivial element of the group changes the sign of every coordinate. Its monomials have even total degree. Define
$$
q=x_0x_1x_2x_3,\qquad
B=1+x_0^4x_1^4x_2^4+x_1^4+x_3^4+x_2^4+x_0^4 .
$$
Both belong to $S$. The exceptional affine chart of the global E11 pencil is identified with
$$
\operatorname{Spec} S[t]/(q+tB).
$$
The distinguished point lies over the augmentation on $S$ and $t=0$. Write $\mathfrak m$ for the augmentation ideal of $S$, $Y$ for the global pencil, and $o$ for the image of this point in $Y$.

### Proposition 4.1

There is an isomorphism of maximal-ideal-adic completed local rings
$$
\widehat{\mathcal O}_{Y,o}\ \cong\ \widehat{S_{\mathfrak m}} .
$$
It carries the distinguished quartic to the image of $q$. Under this comparison the original parameter $t$ goes to $-q/B$, with $B$ a unit, and the map from $\mathbb C[t]$ goes to substitution at $-q/B$.

The assertion is in the category of completed local rings. Both the quartic and the parameter map are part of the comparison, so the underlying ring isomorphism retains the pencil data used in the degree-one argument.

### Proof

The constant coefficient of $B$ is one, so the distinguished point lies in $D(B)$. Over that open, evaluation at $-q/B$ identifies $S[B^{-1}][t]/(q+tB)$ with $S[B^{-1}]$. The evaluation map fixes the coefficient ring. Localizing at the distinguished point identifies the local ring with $S_{\mathfrak m}$, because $B$ already has a unit image there.

The graph chart maps to $Y$ by an open immersion whose underlying point is $o$. Its stalk map therefore identifies the global stalk with the chart stalk. The identification of the semigroup algebra of even exponents with $S$ sends the distinguished monomial to $q$. This yields the pointed isomorphism before completion.

A ring isomorphism of local rings identifies their maximal ideals and all powers of those ideals. The induced isomorphisms on the quotient rings commute with the transition maps, and passing to the inverse limit gives the displayed isomorphism. Compatibility with the maps from the stalks retains every coefficient. In particular, it retains $q$ and the evaluation homomorphism on all of $\mathbb C[t]$.

The sign action preserves the volume form in dimension four. The toric quotient is Gorenstein, and the nonidentity element has age $4/2=2$, so the Reid–Tai criterion [4] gives a terminal singularity. Terminality alone only rules out crepant exceptional divisors. Here one also has a symplectic argument. The sign action preserves the standard symplectic form, and its nonidentity element fixes a subspace of codimension four. Verbitsky's theorem [3] therefore excludes a symplectic resolution of the linear quotient. For a symplectic quotient any crepant resolution is symplectic [3]. This is a classical conclusion about the quotient. Applying it to a hypothetical degree-one model of the pencil requires a theorem transporting that model to a resolution with the required properties. The completed-ring comparison supplies the pointed germ for that argument.

## 5. Formal correspondence

The Comparator declaration `E11Palomar.quadratic_model_and_pointed_germ` verifies the existential form of Theorem 2.1 together with Proposition 4.1. The declaration requires a covering sector atlas, Cartesian overlaps whose projections factor through the given common faces of the original pencil, and compatible triple transitions. The proof takes the concrete model and its sector schemes and transition maps from `PalomarGeometry.quadraticModel`. Identifying those witnesses with the coordinate presentations of Section 2, and identifying the overlaps with the full inverse images of the common-face opens, are outside the compared statement.

The formal endpoint is `OriginalFinalT1.complete`. Its fiber assertion is `OriginalFinalT1.centralFiber`. The construction uses the explicit pencil charts, the Cartesian sector overlaps, the normalization factorization, and the separate verification of target coverage. The strict normal-crossing assertion uses the reduced fiber and the local component equations for the specified model. The theorem concerns the quadratic construction and its central fiber. It leaves the minimality of the base-change degree to the separate degree-one obstruction.

The lemma `originalE11GlobalOriginCompletionEquiv_parameter` computes the image of the generator in Proposition 4.1. The replay audits it alongside the quartic and polynomial-map lemmas.

## References

[1] J. P. Traverso Gianini, *E11 Paper 1 formal development*, source snapshot R261. See the formal source manifest accompanying this note.

[2] G. Kempf, F. Knudsen, D. Mumford, and B. Saint-Donat, *Toroidal Embeddings I*, Lecture Notes in Mathematics 339, Springer, 1973. <https://doi.org/10.1007/BFb0070318>

[3] M. Verbitsky, *Holomorphic symplectic geometry and orbifold singularities*, Asian Journal of Mathematics 4 (2000), no. 3, Theorems 1.2 and 2.5. <https://arxiv.org/abs/math/9903175>

[4] M. Reid, *Young person's guide to canonical singularities*, Algebraic Geometry, Bowdoin, 1985, Proceedings of Symposia in Pure Mathematics 46, Part 1 (1987), 345–414.
