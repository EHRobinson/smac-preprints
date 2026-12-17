import Mathlib

/-!
# No connected well-ve-covered graph of minimum degree at least two has girth eight

Source: https://arxiv.org/abs/2612.08962
Yasemin Büyükçolak and Kirsti Kuenzel, "Girth Bounds for Well-ve-Covered Graphs" (2026),
Conjecture 5.5.
Credit: @EHRobinson

All graphs are finite, simple and undirected. A vertex `v` ve-dominates an edge `ab` if
`v ∈ N[a] ∪ N[b]`. A set `D` of vertices is ve-dominating if every edge is ve-dominated by
some vertex of `D`; it is minimal if no proper subset of `D` is ve-dominating. A graph is
well-ve-covered if all its minimal independent ve-dominating sets (independent sets that are
minimal ve-dominating sets) have the same cardinality.

The paper proves that a connected well-ve-covered graph with minimum degree at least two has
girth at most nine, with `C₉` the only one of girth nine. Conjecture 5.5 says that girth
eight does not occur: there is no connected well-ve-covered graph `G` with `δ(G) ≥ 2` and
`g(G) = 8`.

Conventions: `SimpleGraph.girth` is the length of a shortest cycle (and `0` for an acyclic
graph), so `G.girth = 8` says that `G` has a cycle and its shortest cycle has length eight.
Minimum degree at least two is stated vertex by vertex.
-/

namespace OMA.S_well_ve_covered_girth_eight

variable {V : Type*}

/-- `v` ve-dominates the edge `ab`: `v ∈ N[a] ∪ N[b]`. -/
def VeDominates (G : SimpleGraph V) (v a b : V) : Prop :=
  v = a ∨ v = b ∨ G.Adj v a ∨ G.Adj v b

/-- `D` is ve-dominating: every edge is ve-dominated by some vertex of `D`. -/
def IsVeDominating (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ a b, G.Adj a b → ∃ v ∈ D, VeDominates G v a b

/-- `D` is a minimal independent ve-dominating set: an independent set that is ve-dominating,
none of whose proper subsets is ve-dominating. -/
def IsMinIndepVeDominating (G : SimpleGraph V) (D : Set V) : Prop :=
  G.IsIndepSet D ∧ IsVeDominating G D ∧ ∀ D' ⊂ D, ¬ IsVeDominating G D'

/-- `G` is well-ve-covered: all minimal independent ve-dominating sets have the same size. -/
def WellVeCovered (G : SimpleGraph V) : Prop :=
  ∀ D₁ D₂ : Set V, IsMinIndepVeDominating G D₁ → IsMinIndepVeDominating G D₂ →
    D₁.ncard = D₂.ncard

/-- Closed-neighborhood incidence, oriented from the center to the vertex. -/
def ClosedAdjacent (G : SimpleGraph V) (d x : V) : Prop := d = x ∨ G.Adj d x

/-- Ordinary vertex domination. -/
def IsDominating (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ x, ∃ d ∈ D, ClosedAdjacent G d x

/-- The closed neighborhoods of the centers partition the vertex set. -/
def IsEfficientDominating (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ x, ∃! d, d ∈ D ∧ ClosedAdjacent G d x

/-- A private edge for a selected vertex. -/
def IsPrivateEdge (G : SimpleGraph V) (D : Set V) (v a b : V) : Prop :=
  G.Adj a b ∧ VeDominates G v a b ∧
    ∀ w ∈ D, VeDominates G w a b → w = v

/-- A cyclically ordered nine-cycle whose centers occupy positions 0, 3, and 6. -/
def IsAlignedNineCycle (G : SimpleGraph V) (D : Set V) (c : Fin 9 → V) : Prop :=
  Function.Injective c ∧ (∀ i, G.Adj (c i) (c (i + 1))) ∧
    c 0 ∈ D ∧ c 3 ∈ D ∧ c 6 ∈ D

/-- Distance layers, used only with a connected graph. -/
def Layer (G : SimpleGraph V) (r : V) (n : ℕ) : Set V := {x | G.dist r x = n}

/-- The four inserted vertices in the exchange of Section 3 of the accompanying article. -/
def ExchangeInserted (c : Fin 9 → V) (t : V) : Set V := {c 1, c 8, c 4, t}

/-- Centers retained before deleting the blocked centers. -/
def ExchangeRetained (D : Set V) (c : Fin 9 → V) : Set V := D \ {c 0, c 3, c 6}

/-- A retained center is blocked when every one of its neighbors meets the inserted set. -/
def ExchangeBlocked (G : SimpleGraph V) (D : Set V) (c : Fin 9 → V) (t : V) : Set V :=
  {h | h ∈ ExchangeRetained D c ∧
    ∀ u, G.Adj h u → ∃ v ∈ ExchangeInserted c t, G.Adj u v}

lemma dominating_veDominating (G : SimpleGraph V) {D : Set V}
    (hD : IsDominating G D) : IsVeDominating G D := by
  intro a b _
  obtain ⟨d, hd, hda⟩ := hD a
  exact ⟨d, hd, hda.elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inl)⟩

lemma efficient_dominating (G : SimpleGraph V) {D : Set V}
    (hD : IsEfficientDominating G D) : IsDominating G D := by
  intro x
  obtain ⟨d, hd, _⟩ := hD x
  exact ⟨d, hd⟩

lemma efficient_independent (G : SimpleGraph V) {D : Set V}
    (hD : IsEfficientDominating G D) : G.IsIndepSet D := by
  intro a ha b hb hab hadj
  exact hab ((hD b).unique ⟨ha, Or.inr hadj⟩ ⟨hb, Or.inl rfl⟩)

open scoped Classical in
lemma efficient_partition_card [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : Set V} (hD : IsEfficientDominating G D) :
    (∑ d ∈ D.toFinset, G.degree d) + D.ncard = Fintype.card V := by
  classical
  let B : V → Finset V := fun d => insert d (G.neighborFinset d)
  have hmem : ∀ d x, x ∈ B d ↔ ClosedAdjacent G d x := by
    intro d x
    simp [B, ClosedAdjacent, eq_comm]
  have hdisj : (D.toFinset : Set V).PairwiseDisjoint B := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    exact hab ((hD x).unique ⟨Set.mem_toFinset.mp ha, (hmem a x).mp hxa⟩
      ⟨Set.mem_toFinset.mp hb, (hmem b x).mp hxb⟩)
  have huniv : D.toFinset.biUnion B = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Set.mem_toFinset, Finset.mem_univ, iff_true]
    obtain ⟨d, hd, _⟩ := hD x
    exact ⟨d, hd.1, (hmem d x).mpr hd.2⟩
  have hcard := Finset.card_biUnion hdisj
  rw [huniv] at hcard
  have hBcard : ∀ d, (B d).card = G.degree d + 1 := by
    intro d
    simp [B]
  rw [Set.ncard_eq_toFinset_card']
  simpa [hBcard, Finset.sum_add_distrib] using hcard.symm

lemma minimal_iff_private_edges (G : SimpleGraph V) (D : Set V) :
    IsMinIndepVeDominating G D ↔ G.IsIndepSet D ∧ IsVeDominating G D ∧
      ∀ v ∈ D, ∃ a b, IsPrivateEdge G D v a b := by
  classical
  constructor
  · rintro ⟨hi, hd, hm⟩
    refine ⟨hi, hd, ?_⟩
    intro v hv
    have hn : ¬ IsVeDominating G (D \ {v}) := by
      apply hm
      exact ⟨Set.sdiff_subset, fun h => (h hv).2 rfl⟩
    simp only [IsVeDominating, not_forall, not_exists, not_and] at hn
    obtain ⟨a, b, hab, hn⟩ := hn
    obtain ⟨w, hw, hwa⟩ := hd a b hab
    have hwv : w = v := by
      by_contra hne
      exact hn w ⟨hw, hne⟩ hwa
    subst w
    refine ⟨a, b, hab, hwa, ?_⟩
    intro w hw hwb
    by_contra hne
    exact hn w ⟨hw, hne⟩ hwb
  · rintro ⟨hi, hd, hp⟩
    refine ⟨hi, hd, ?_⟩
    intro E hE hdom
    obtain ⟨v, hv, hvE⟩ := Set.exists_of_ssubset hE
    obtain ⟨a, b, hab, _, hpriv⟩ := hp v hv
    obtain ⟨w, hw, hwa⟩ := hdom a b hab
    have hwv := hpriv w (hE.1 hw) hwa
    exact hvE (hwv ▸ hw)

lemma exists_minimal_subset [Fintype V] (G : SimpleGraph V) {D : Set V}
    (hi : G.IsIndepSet D) (hd : IsVeDominating G D) :
    ∃ E ⊆ D, IsMinIndepVeDominating G E := by
  obtain ⟨E, hE⟩ := exists_minimalFor_of_wellFoundedLT
    (fun E : Set V => E ⊆ D ∧ IsVeDominating G E) Set.ncard ⟨D, Set.Subset.rfl, hd⟩
  refine ⟨E, hE.prop.1, hi.mono hE.prop.1, hE.prop.2, ?_⟩
  intro F hF hf
  exact hE.not_lt ⟨hF.1.trans hE.prop.1, hf⟩ (Set.ncard_lt_ncard hF)

lemma efficient_minimal [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, 1 ≤ G.degree v) {D : Set V} (hD : IsEfficientDominating G D) :
    IsMinIndepVeDominating G D := by
  apply (minimal_iff_private_edges G D).mpr
  refine ⟨efficient_independent G hD, dominating_veDominating G (efficient_dominating G hD), ?_⟩
  intro d hd
  obtain ⟨u, hdu⟩ := (G.degree_pos_iff_exists_adj d).mp (hdeg d)
  refine ⟨d, u, hdu, Or.inl rfl, ?_⟩
  intro w hw hcov
  rcases hcov with hwd | hwu | hwd | hwu
  · exact hwd
  · exact (hD u).unique ⟨hw, Or.inl hwu⟩ ⟨hd, Or.inr hdu⟩
  · exact (hD d).unique ⟨hw, Or.inr hwd⟩ ⟨hd, Or.inl rfl⟩
  · exact (hD u).unique ⟨hw, Or.inr hwu⟩ ⟨hd, Or.inr hdu⟩

lemma exists_minimal [Fintype V] (G : SimpleGraph V) :
    ∃ D, IsMinIndepVeDominating G D := by
  classical
  obtain ⟨D, hD⟩ := exists_maximal_of_wellFoundedGT G.IsIndepSet
    ⟨∅, by simp [SimpleGraph.IsIndepSet]⟩
  have hd : IsDominating G D := by
    intro x
    by_contra hn
    have hn' : ∀ d ∈ D, d ≠ x ∧ ¬ G.Adj d x := by
      simpa only [ClosedAdjacent, not_exists, not_and, not_or] using hn
    have hx : x ∉ D := fun hx => (hn' x hx).1 rfl
    have hi : G.IsIndepSet (insert x D) := by
      intro a ha b hb hab
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact False.elim (hab rfl)
      · exact fun h => (hn' b hb).2 h.symm
      · exact (hn' a ha).2
      · exact hD.prop ha hb hab
    exact hx (hD.2 hi (Set.subset_insert x D) (Set.mem_insert x D))
  have hv : IsVeDominating G D := by
    intro a b _
    obtain ⟨d, hd, hda⟩ := hd a
    exact ⟨d, hd, hda.elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inl)⟩
  obtain ⟨E, _, hE⟩ := exists_minimal_subset G hD.prop hv
  exact ⟨E, hE⟩

lemma common_size_le [Fintype V] (G : SimpleGraph V) (hw : WellVeCovered G)
    {D E : Set V} (hD : IsMinIndepVeDominating G D)
    (hi : G.IsIndepSet E) (hd : IsVeDominating G E) : D.ncard ≤ E.ncard := by
  obtain ⟨F, hFE, hF⟩ := exists_minimal_subset G hi hd
  rw [hw D F hD hF]
  exact Set.ncard_le_ncard hFE

lemma no_triangle (G : SimpleGraph V) (hg : 8 ≤ G.girth) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      simp [w, hbc.ne, hca.ne, hab.ne.symm]
    · simp [w]
  have := G.girth_le_length hw
  simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

lemma no_pentagon (G : SimpleGraph V) (hg : 8 ≤ G.girth) {a b c d e : V}
    (hn : [b, c, d, e, a].Nodup)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a) : False := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hea .nil))))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      simpa [w] using hn
    · simp [w]
  have := G.girth_le_length hw
  simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

/-- Contracting all centers adjacent to a vertex preserves ve-domination. -/
lemma common_neighbor_replacement (G : SimpleGraph V) (hg : 8 ≤ G.girth)
    {D : Set V} (hi : G.IsIndepSet D) (hd : IsDominating G D) (x : V) :
    let E := insert x {d ∈ D | ¬ G.Adj x d}
    G.IsIndepSet E ∧ IsVeDominating G E := by
  classical
  dsimp
  constructor
  · intro a ha b hb hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact False.elim (hab rfl)
    · exact hb.2
    · exact fun h => ha.2 h.symm
    · exact hi ha.1 hb.1 hab
  · intro a b hab
    by_contra hn
    have hn' : ∀ w ∈ insert x {d ∈ D | ¬ G.Adj x d}, ¬ VeDominates G w a b := by
      simpa only [not_exists, not_and] using hn
    have hxa : x ≠ a ∧ x ≠ b ∧ ¬ G.Adj x a ∧ ¬ G.Adj x b := by
      simpa only [VeDominates, not_or] using hn' x (Set.mem_insert x _)
    obtain ⟨u, huD, hua⟩ := hd a
    obtain ⟨v, hvD, hvb⟩ := hd b
    have hxu : G.Adj x u := by
      by_contra h
      apply hn' u (Or.inr ⟨huD, h⟩)
      exact hua.elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inl)
    have hxv : G.Adj x v := by
      by_contra h
      apply hn' v (Or.inr ⟨hvD, h⟩)
      exact hvb.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)
    have hua' : G.Adj u a := by
      rcases hua with rfl | h
      · exact False.elim (hxa.2.2.1 hxu)
      · exact h
    have hvb' : G.Adj v b := by
      rcases hvb with rfl | h
      · exact False.elim (hxa.2.2.2 hxv)
      · exact h
    by_cases huv : u = v
    · subst v
      exact no_triangle G hg hua' hab hvb'.symm
    · have hub : u ≠ b := by rintro rfl; exact hxa.2.2.2 hxu
      have hva : v ≠ a := by rintro rfl; exact hxa.2.2.1 hxv
      have hnodup : [u, a, b, v, x].Nodup := by
        simp [hua'.ne, hub, huv, hxu.ne.symm, hab.ne, hva.symm,
          hxa.1.symm, hvb'.ne.symm, hxa.2.1.symm, hxv.ne.symm]
      exact no_pentagon G hg hnodup hxu hua' hab hvb'.symm hxv.symm

/-! ### Helpers for the domination bridge (`bridge_` prefix) -/

/-- Closed neighbourhood `N[D]` of a set. -/
def bridge_N (G : SimpleGraph V) (D : Set V) : Set V := {x | ∃ d ∈ D, ClosedAdjacent G d x}

/-- `E_v`: the vertices whose only neighbour in `D` is `v`. -/
def bridge_E (G : SimpleGraph V) (D : Set V) (v : V) : Set V :=
  {x | G.Adj v x ∧ ∀ e ∈ D, G.Adj e x → e = v}

/-- `A_v`: the members of `E_v` with a neighbour outside `N[D]`. -/
def bridge_A (G : SimpleGraph V) (D : Set V) (v : V) : Set V :=
  {x | x ∈ bridge_E G D v ∧ ∃ z, G.Adj x z ∧ z ∉ bridge_N G D}

/-- `D` is a minimal independent ve-dominating set maximizing `|N[D]|`. -/
def bridge_Best (G : SimpleGraph V) (D : Set V) : Prop :=
  IsMinIndepVeDominating G D ∧ ∀ D', IsMinIndepVeDominating G D' →
    (bridge_N G D').ncard ≤ (bridge_N G D).ncard

lemma bridge_mem_N {G : SimpleGraph V} {D : Set V} {x : V} :
    x ∈ bridge_N G D ↔ ∃ d ∈ D, ClosedAdjacent G d x := Iff.rfl

lemma bridge_mem_E {G : SimpleGraph V} {D : Set V} {v x : V} :
    x ∈ bridge_E G D v ↔ G.Adj v x ∧ ∀ e ∈ D, G.Adj e x → e = v := Iff.rfl

lemma bridge_mem_A {G : SimpleGraph V} {D : Set V} {v x : V} :
    x ∈ bridge_A G D v ↔ x ∈ bridge_E G D v ∧ ∃ z, G.Adj x z ∧ z ∉ bridge_N G D := Iff.rfl

lemma bridge_veDom_iff (G : SimpleGraph V) (D : Set V) :
    IsVeDominating G D ↔ ∀ a b, G.Adj a b → a ∈ bridge_N G D ∨ b ∈ bridge_N G D := by
  constructor
  · intro h a b hab
    obtain ⟨v, hv, hva⟩ := h a b hab
    rcases hva with h1 | h1 | h1 | h1
    · exact Or.inl (bridge_mem_N.mpr ⟨v, hv, Or.inl h1⟩)
    · exact Or.inr (bridge_mem_N.mpr ⟨v, hv, Or.inl h1⟩)
    · exact Or.inl (bridge_mem_N.mpr ⟨v, hv, Or.inr h1⟩)
    · exact Or.inr (bridge_mem_N.mpr ⟨v, hv, Or.inr h1⟩)
  · intro h a b hab
    rcases h a b hab with h2 | h2
    · obtain ⟨d, hd, h1 | h1⟩ := bridge_mem_N.mp h2
      · exact ⟨d, hd, Or.inl h1⟩
      · exact ⟨d, hd, Or.inr (Or.inr (Or.inl h1))⟩
    · obtain ⟨d, hd, h1 | h1⟩ := bridge_mem_N.mp h2
      · exact ⟨d, hd, Or.inr (Or.inl h1)⟩
      · exact ⟨d, hd, Or.inr (Or.inr (Or.inr h1))⟩

lemma bridge_private_iff (G : SimpleGraph V) {D : Set V} (hi : G.IsIndepSet D) {v : V}
    (hv : v ∈ D) : (∃ a b, IsPrivateEdge G D v a b) ↔ ∃ p, p ∈ bridge_E G D v := by
  constructor
  · rintro ⟨a, b, hab, hva, hpriv⟩
    rcases hva with h1 | h1 | h1 | h1
    · rw [← h1] at hab
      exact ⟨b, bridge_mem_E.mpr ⟨hab, fun e he heb =>
        hpriv e he (Or.inr (Or.inr (Or.inr heb)))⟩⟩
    · rw [← h1] at hab
      exact ⟨a, bridge_mem_E.mpr ⟨hab.symm, fun e he hea =>
        hpriv e he (Or.inr (Or.inr (Or.inl hea)))⟩⟩
    · exact ⟨a, bridge_mem_E.mpr ⟨h1, fun e he hea =>
        hpriv e he (Or.inr (Or.inr (Or.inl hea)))⟩⟩
    · exact ⟨b, bridge_mem_E.mpr ⟨h1, fun e he heb =>
        hpriv e he (Or.inr (Or.inr (Or.inr heb)))⟩⟩
  · rintro ⟨p, hpE⟩
    obtain ⟨hvp, hp⟩ := bridge_mem_E.mp hpE
    refine ⟨v, p, hvp, Or.inl rfl, ?_⟩
    intro w hw hwv
    rcases hwv with h1 | h1 | h1 | h1
    · exact h1
    · rw [h1] at hw
      exact absurd hvp (hi hv hw (G.ne_of_adj hvp))
    · by_contra hne
      exact hi hw hv hne h1
    · exact hp w hw h1

lemma bridge_minimal_of_le [Fintype V] (G : SimpleGraph V) (hw : WellVeCovered G)
    {D D' : Set V} (hD : IsMinIndepVeDominating G D) (hi : G.IsIndepSet D')
    (hd : IsVeDominating G D') (hle : D'.ncard ≤ D.ncard) :
    IsMinIndepVeDominating G D' := by
  refine ⟨hi, hd, fun E hE hEd => ?_⟩
  have h1 := common_size_le G hw hD (hi.mono hE.1) hEd
  have h2 := Set.ncard_lt_ncard hE
  omega

lemma bridge_no_quad (G : SimpleGraph V) (hg : 8 ≤ G.girth) {a b c d : V}
    (hn : [b, c, d, a].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hda : G.Adj d a) : False := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      simpa [w] using hn
    · simp [w]
  have := G.girth_le_length hw
  simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

lemma bridge_no_hept (G : SimpleGraph V) (hg : 8 ≤ G.girth) {a b c d e f k : V}
    (hn : [b, c, d, e, f, k, a].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hde : G.Adj d e) (hef : G.Adj e f) (hfk : G.Adj f k)
    (hka : G.Adj k a) : False := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef
    (.cons hfk (.cons hka .nil))))))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      simpa [w] using hn
    · simp [w]
  have := G.girth_le_length hw
  simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

lemma bridge_exists_best [Fintype V] (G : SimpleGraph V) : ∃ D, bridge_Best G D := by
  obtain ⟨D, hD⟩ := exists_minimalFor_of_wellFoundedLT
    (fun D : Set V => IsMinIndepVeDominating G D)
    (fun D => Nat.card V - (bridge_N G D).ncard) (exists_minimal G)
  refine ⟨D, hD.prop, fun D' hD' => ?_⟩
  have h1 : ¬ (Nat.card V - (bridge_N G D').ncard < Nat.card V - (bridge_N G D).ncard) :=
    hD.not_lt hD'
  have h2 := Set.ncard_le_ncard (Set.subset_univ (bridge_N G D'))
  have h3 := Set.ncard_le_ncard (Set.subset_univ (bridge_N G D))
  rw [Set.ncard_univ] at h2 h3
  omega

/-- Singleton swaps: if `E_d = {t}`, swapping `d` for `t` stays in the family and keeps `N[D]`. -/
lemma bridge_single_swap [Fintype V] (G : SimpleGraph V) (hw : WellVeCovered G)
    {D : Set V} (hD : bridge_Best G D) {d t : V} (hd : d ∈ D)
    (hE : ∀ x, x ∈ bridge_E G D d ↔ x = t) :
    bridge_Best G (insert t (D \ {d})) ∧
      bridge_N G (insert t (D \ {d})) = bridge_N G D := by
  obtain ⟨hmin, hmax⟩ := hD
  have hi := hmin.1
  have htE := bridge_mem_E.mp ((hE t).mpr rfl)
  have htD : t ∉ D := fun h => hi hd h (G.ne_of_adj htE.1) htE.1
  have hi' : G.IsIndepSet (insert t (D \ {d})) := by
    intro a ha b hb hab hadj
    rcases ha with ha | ⟨ha, had⟩ <;> rcases hb with hb | ⟨hb, hbd⟩
    · exact hab (ha.trans hb.symm)
    · rw [ha] at hadj
      exact hbd (htE.2 b hb hadj.symm)
    · rw [hb] at hadj
      exact had (htE.2 a ha hadj)
    · exact hi ha hb hab hadj
  have hsub : bridge_N G D ⊆ bridge_N G (insert t (D \ {d})) := by
    intro x hx
    obtain ⟨e, he, hex⟩ := bridge_mem_N.mp hx
    by_cases hed : e = d
    · rw [hed] at hex
      rcases hex with hex | hex
      · rw [← hex]
        exact bridge_mem_N.mpr ⟨t, Set.mem_insert _ _, Or.inr htE.1.symm⟩
      · by_cases hxt : x = t
        · exact bridge_mem_N.mpr ⟨t, Set.mem_insert _ _, Or.inl hxt.symm⟩
        · have hxE : x ∉ bridge_E G D d := fun h => hxt ((hE x).mp h)
          rw [bridge_mem_E] at hxE
          push_neg at hxE
          obtain ⟨f, hf, hfx, hfe⟩ := hxE hex
          exact bridge_mem_N.mpr ⟨f, Set.mem_insert_of_mem _ ⟨hf, hfe⟩, Or.inr hfx⟩
    · exact bridge_mem_N.mpr ⟨e, Set.mem_insert_of_mem _ ⟨he, hed⟩, hex⟩
  have hd' : IsVeDominating G (insert t (D \ {d})) :=
    (bridge_veDom_iff G _).mpr fun a b hab =>
      ((bridge_veDom_iff G D).mp hmin.2.1 a b hab).imp (fun h => hsub h) (fun h => hsub h)
  have hcard : (insert t (D \ {d})).ncard ≤ D.ncard := by
    rw [Set.ncard_insert_of_notMem (fun h => htD h.1), Set.ncard_sdiff_singleton_add_one hd]
  have hmin' := bridge_minimal_of_le G hw hmin hi' hd' hcard
  have hle := hmax _ hmin'
  have heq : bridge_N G D = bridge_N G (insert t (D \ {d})) :=
    Set.eq_of_subset_of_ncard_le hsub hle
  refine ⟨⟨hmin', fun D'' h'' => ?_⟩, heq.symm⟩
  rw [← heq]
  exact hmax D'' h''

/-- Swapping a singleton `E_d = {t}` with `t` adjacent to `y ∈ E_v` removes exactly `y`
from `E_v` and keeps every other member of `A_v`. -/
lemma bridge_swap_shrinks [Fintype V] (G : SimpleGraph V) (hw : WellVeCovered G)
    (hg : 8 ≤ G.girth) {D : Set V} (hD : bridge_Best G D) {v y p d t : V}
    (hv : v ∈ D) (hy : y ∈ bridge_E G D v) (hp : p ∈ bridge_A G D v) (hpy : p ≠ y)
    (hd : d ∈ D) (hdv : d ≠ v) (hE : ∀ x, x ∈ bridge_E G D d ↔ x = t)
    (hty : G.Adj t y) :
    ∃ D', bridge_Best G D' ∧ v ∈ D' ∧ p ∈ bridge_A G D' v ∧
      (bridge_E G D' v).ncard < (bridge_E G D v).ncard := by
  obtain ⟨hB', hN'⟩ := bridge_single_swap G hw hD hd hE
  have hi := hD.1.1
  have htE := bridge_mem_E.mp ((hE t).mpr rfl)
  have hyE := bridge_mem_E.mp hy
  obtain ⟨hpE, z, hpz, hz⟩ := bridge_mem_A.mp hp
  have hpE' := bridge_mem_E.mp hpE
  have htD : t ∉ D := fun h => hi hd h (G.ne_of_adj htE.1) htE.1
  have hyD : y ∉ D := fun h => hi hv h (G.ne_of_adj hyE.1) hyE.1
  have hpD : p ∉ D := fun h => hi hv h (G.ne_of_adj hpE'.1) hpE'.1
  have hvt : ¬ G.Adj v t := fun h => hdv (htE.2 v hv h).symm
  refine ⟨insert t (D \ {d}), hB', Set.mem_insert_of_mem _ ⟨hv, fun h => hdv h.symm⟩, ?_, ?_⟩
  · refine bridge_mem_A.mpr ⟨bridge_mem_E.mpr ⟨hpE'.1, ?_⟩, z, hpz, by rw [hN']; exact hz⟩
    intro e he hep
    rcases he with he | ⟨he, _⟩
    · exfalso
      rw [he] at hep
      have hpt : p ≠ t := fun h => hvt (h ▸ hpE'.1)
      have hpv : p ≠ v := (ne_of_mem_of_not_mem hv hpD).symm
      have hty' : t ≠ y := G.ne_of_adj hty
      have htv : t ≠ v := (ne_of_mem_of_not_mem hv htD).symm
      have hyv : y ≠ v := (ne_of_mem_of_not_mem hv hyD).symm
      exact bridge_no_quad G hg (by simp [hpt, hpy, hpv, hty', htv, hyv])
        hpE'.1 hep.symm hty hyE.1.symm
    · exact hpE'.2 e he hep
  · refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    refine (Set.ssubset_iff_of_subset ?_).mpr ⟨y, hy, ?_⟩
    · intro x hx
      obtain ⟨hvx, hx'⟩ := bridge_mem_E.mp hx
      refine bridge_mem_E.mpr ⟨hvx, fun e he hex => ?_⟩
      by_cases hed : e = d
      · exfalso
        rw [hed] at hex
        have hxD : x ∉ D := fun h => hi hv h (G.ne_of_adj hvx) hvx
        have hxy : x ≠ y := by
          intro h
          rw [h] at hx'
          exact (ne_of_mem_of_not_mem hv htD) (hx' t (Set.mem_insert _ _) hty).symm
        have hxd : x ≠ d := (ne_of_mem_of_not_mem hd hxD).symm
        have hxt : x ≠ t := fun h => hvt (h ▸ hvx)
        have hxv : x ≠ v := (ne_of_mem_of_not_mem hv hxD).symm
        have hdt : d ≠ t := ne_of_mem_of_not_mem hd htD
        have hdy : d ≠ y := ne_of_mem_of_not_mem hd hyD
        have hty' : t ≠ y := G.ne_of_adj hty
        have htv : t ≠ v := (ne_of_mem_of_not_mem hv htD).symm
        have hyv : y ≠ v := (ne_of_mem_of_not_mem hv hyD).symm
        exact no_pentagon G hg (by simp [hxd, hxt, hxy, hxv, hdt, hdy, hdv, hty', htv, hyv])
          hvx hex.symm htE.1 hty hyE.1.symm
      · exact hx' e (Set.mem_insert_of_mem _ ⟨he, hed⟩) hex
    · intro hy'
      exact (ne_of_mem_of_not_mem hv htD)
        ((bridge_mem_E.mp hy').2 t (Set.mem_insert _ _) hty).symm

/-- The heart of the bridge: a pair `(D, v)` with `A_v ≠ ∅` and `|E_v|` minimal is impossible. -/
lemma bridge_core [Fintype V] (G : SimpleGraph V) (hw : WellVeCovered G) (hg : 8 ≤ G.girth)
    {D : Set V} (hD : bridge_Best G D) {v : V} (hv : v ∈ D)
    (hA : (bridge_A G D v).Nonempty)
    (hmin : ∀ D' v', bridge_Best G D' → v' ∈ D' → (bridge_A G D' v').Nonempty →
      (bridge_E G D v).ncard ≤ (bridge_E G D' v').ncard) : False := by
  classical
  have : Nonempty V := ⟨v⟩
  have hi := hD.1.1
  have hvd := (bridge_veDom_iff G D).mp hD.1.2.1
  -- basic facts
  have hDN : ∀ e ∈ D, e ∈ bridge_N G D := fun e he => bridge_mem_N.mpr ⟨e, he, Or.inl rfl⟩
  have hEN : ∀ c ∈ D, ∀ x ∈ bridge_E G D c, x ∈ bridge_N G D := fun c hc x hx =>
    bridge_mem_N.mpr ⟨c, hc, Or.inr (bridge_mem_E.mp hx).1⟩
  have hED : ∀ c ∈ D, ∀ x ∈ bridge_E G D c, x ∉ D := fun c hc x hx h =>
    hi hc h (G.ne_of_adj (bridge_mem_E.mp hx).1) (bridge_mem_E.mp hx).1
  have hEne : ∀ c ∈ D, ∀ c', c ≠ c' → ∀ x ∈ bridge_E G D c, ∀ x' ∈ bridge_E G D c', x ≠ x' := by
    intro c hc c' hcc x hx x' hx' h
    rw [h] at hx
    exact hcc ((bridge_mem_E.mp hx').2 c hc (bridge_mem_E.mp hx).1)
  have hZN : ∀ z, z ∉ bridge_N G D → ∀ x ∈ bridge_N G D, z ≠ x := fun z hz x hx h =>
    hz (h ▸ hx)
  obtain ⟨p0, hp0⟩ := hA
  -- some `y ∈ E_v` other than `p0`
  have hy : ∃ y ∈ bridge_E G D v, y ≠ p0 := by
    by_contra hcon
    push_neg at hcon
    have hE : ∀ x, x ∈ bridge_E G D v ↔ x = p0 := fun x =>
      ⟨hcon x, fun h => by rw [h]; exact (bridge_mem_A.mp hp0).1⟩
    obtain ⟨_, hN⟩ := bridge_single_swap G hw hD hv hE
    obtain ⟨_, z, hpz, hz⟩ := bridge_mem_A.mp hp0
    apply hz
    rw [← hN]
    exact bridge_mem_N.mpr ⟨p0, Set.mem_insert _ _, Or.inr hpz⟩
  obtain ⟨y, hy, hyp0⟩ := hy
  have hyE := bridge_mem_E.mp hy
  have hyN := hEN v hv y hy
  have hyD := hED v hv y hy
  -- the swap fact (*)
  have hstar : ∀ d ∈ D, d ≠ v → ∀ t, (∀ x, x ∈ bridge_E G D d ↔ x = t) → ¬ G.Adj t y := by
    intro d hd hdv t hE hty
    obtain ⟨D', hB', hv', hp', hlt⟩ :=
      bridge_swap_shrinks G hw hg hD hv hy hp0 hyp0.symm hd hdv hE hty
    exact absurd (hmin D' v hB' hv' ⟨p0, hp'⟩) (not_le.mpr hlt)
  -- choice of outside neighbours
  have hex : ∀ p ∈ bridge_A G D v, ∃ z, G.Adj p z ∧ z ∉ bridge_N G D :=
    fun p hp => (bridge_mem_A.mp hp).2
  choose! f hfa hfz using hex
  have hAE : ∀ p ∈ bridge_A G D v, p ∈ bridge_E G D v := fun p hp => (bridge_mem_A.mp hp).1
  -- the replacement set
  obtain ⟨Ds, hDs⟩ : ∃ Ds : Set V,
      Ds = insert y ((D \ {v}) ∪ f '' {p | p ∈ bridge_A G D v ∧ p ≠ y}) := ⟨_, rfl⟩
  have hmemDs : ∀ m, m ∈ Ds ↔ m = y ∨ (m ∈ D ∧ m ≠ v) ∨
      ∃ p, p ∈ bridge_A G D v ∧ p ≠ y ∧ f p = m := by
    intro m
    rw [hDs]
    constructor
    · rintro (hm | ⟨hmD, hmv⟩ | ⟨p, ⟨hpA, hpy⟩, hpm⟩)
      · exact Or.inl hm
      · exact Or.inr (Or.inl ⟨hmD, hmv⟩)
      · exact Or.inr (Or.inr ⟨p, hpA, hpy, hpm⟩)
    · rintro (hm | ⟨hmD, hmv⟩ | ⟨p, hpA, hpy, hpm⟩)
      · exact Or.inl hm
      · exact Or.inr (Or.inl ⟨hmD, hmv⟩)
      · exact Or.inr (Or.inr ⟨p, ⟨hpA, hpy⟩, hpm⟩)
  have hyDs : y ∈ Ds := (hmemDs y).mpr (Or.inl rfl)
  have hDDs : ∀ e ∈ D, e ≠ v → e ∈ Ds := fun e he hev => (hmemDs e).mpr (Or.inr (Or.inl ⟨he, hev⟩))
  have hfDs : ∀ p ∈ bridge_A G D v, p ≠ y → f p ∈ Ds := fun p hp hpy =>
    (hmemDs (f p)).mpr (Or.inr (Or.inr ⟨p, hp, hpy, rfl⟩))
  -- y has no neighbour among the f p
  have hyf : ∀ p ∈ bridge_A G D v, p ≠ y → ¬ G.Adj y (f p) := by
    intro p hp hpy hadj
    have hpE := bridge_mem_E.mp (hAE p hp)
    have h1 : y ≠ f p := (hZN (f p) (hfz p hp) y hyN).symm
    have h3 : y ≠ v := (ne_of_mem_of_not_mem hv hyD).symm
    have h4 : f p ≠ p := hZN (f p) (hfz p hp) p (hEN v hv p (hAE p hp))
    have h5 : f p ≠ v := hZN (f p) (hfz p hp) v (hDN v hv)
    have h6 : p ≠ v := (ne_of_mem_of_not_mem hv (hED v hv p (hAE p hp))).symm
    exact bridge_no_quad G hg (by simp [h1, hpy.symm, h3, h4, h5, h6])
      hyE.1 hadj (hfa p hp).symm hpE.1.symm
  -- independence
  have hiDs : G.IsIndepSet Ds := by
    have hyb : ∀ b ∈ Ds, ¬ G.Adj y b := by
      intro b hb hadj
      rcases (hmemDs b).mp hb with hb | ⟨hbD, hbv⟩ | ⟨p, hpA, hpy, hpb⟩
      · rw [hb] at hadj; exact G.ne_of_adj hadj rfl
      · exact hbv (hyE.2 b hbD hadj.symm)
      · rw [← hpb] at hadj; exact hyf p hpA hpy hadj
    have hab : ∀ a ∈ Ds, ∀ b ∈ Ds, a ≠ y → b ≠ y → a ≠ b → ¬ G.Adj a b := by
      intro a ha b hb hay hby hab hadj
      rcases (hmemDs a).mp ha with ha | ⟨haD, _⟩ | ⟨p, hpA, _, hpa⟩
      · exact hay ha
      · rcases (hmemDs b).mp hb with hb | ⟨hbD, _⟩ | ⟨q, hqA, _, hqb⟩
        · exact hby hb
        · exact hi haD hbD hab hadj
        · rw [← hqb] at hadj
          exact hfz q hqA (bridge_mem_N.mpr ⟨a, haD, Or.inr hadj⟩)
      · rcases (hmemDs b).mp hb with hb | ⟨hbD, _⟩ | ⟨q, hqA, _, hqb⟩
        · exact hby hb
        · rw [← hpa] at hadj
          exact hfz p hpA (bridge_mem_N.mpr ⟨b, hbD, Or.inr hadj.symm⟩)
        · rw [← hpa, ← hqb] at hadj
          rcases hvd _ _ hadj with h | h
          · exact hfz p hpA h
          · exact hfz q hqA h
    intro a ha b hb hne hadj
    by_cases hay : a = y
    · rw [hay] at hadj; exact hyb b hb hadj
    by_cases hby : b = y
    · rw [hby] at hadj; exact hyb a ha hadj.symm
    exact hab a ha b hb hay hby hne hadj
  -- ve-domination
  have hout : ∀ x, x ∉ bridge_N G Ds →
      x ∉ bridge_N G D ∨ (x ∈ bridge_E G D v ∧ x ∉ bridge_A G D v) := by
    intro x hx
    by_cases hxN : x ∈ bridge_N G D
    · right
      obtain ⟨e, he, hex⟩ := bridge_mem_N.mp hxN
      have hev : e = v := by
        by_contra hev
        exact hx (bridge_mem_N.mpr ⟨e, hDDs e he hev, hex⟩)
      rw [hev] at hex
      rcases hex with hvx | hvx
      · exfalso
        apply hx
        exact bridge_mem_N.mpr ⟨y, hyDs, Or.inr (by rw [← hvx]; exact hyE.1.symm)⟩
      · have hxE : x ∈ bridge_E G D v := by
          refine bridge_mem_E.mpr ⟨hvx, fun e' he' he'x => ?_⟩
          by_contra hne
          exact hx (bridge_mem_N.mpr ⟨e', hDDs e' he' hne, Or.inr he'x⟩)
        refine ⟨hxE, fun hxA => ?_⟩
        by_cases hxy : x = y
        · exact hx (bridge_mem_N.mpr ⟨y, hyDs, Or.inl hxy.symm⟩)
        · exact hx (bridge_mem_N.mpr ⟨f x, hfDs x hxA hxy, Or.inr (hfa x hxA).symm⟩)
    · exact Or.inl hxN
  have hvdDs : IsVeDominating G Ds := by
    apply (bridge_veDom_iff G Ds).mpr
    intro a b hab
    by_contra hcon
    push_neg at hcon
    rcases hout a hcon.1 with ha | ⟨haE, haA⟩ <;> rcases hout b hcon.2 with hb | ⟨hbE, hbA⟩
    · rcases hvd a b hab with h | h
      · exact ha h
      · exact hb h
    · exact hbA (bridge_mem_A.mpr ⟨hbE, a, hab.symm, ha⟩)
    · exact haA (bridge_mem_A.mpr ⟨haE, b, hab, hb⟩)
    · exact no_triangle G hg (bridge_mem_E.mp haE).1 hab (bridge_mem_E.mp hbE).1.symm
  -- private neighbours
  have hprivY : ∃ q, q ∈ bridge_E G Ds y := by
    refine ⟨v, bridge_mem_E.mpr ⟨hyE.1.symm, fun e he hev => ?_⟩⟩
    rcases (hmemDs e).mp he with he | ⟨heD, hne⟩ | ⟨p, hpA, _, hpe⟩
    · exact he
    · exact absurd hev (hi heD hv hne)
    · rw [← hpe] at hev
      exact absurd (bridge_mem_N.mpr ⟨v, hv, Or.inr hev.symm⟩) (hfz p hpA)
  have hprivF : ∀ p ∈ bridge_A G D v, p ≠ y → ∃ q, q ∈ bridge_E G Ds (f p) := by
    intro p hpA hpy
    have hpE := bridge_mem_E.mp (hAE p hpA)
    refine ⟨p, bridge_mem_E.mpr ⟨(hfa p hpA).symm, fun e he hep => ?_⟩⟩
    rcases (hmemDs e).mp he with he | ⟨heD, hne⟩ | ⟨p', hpA', _, hpe⟩
    · rw [he] at hep
      exact (no_triangle G hg hyE.1 hep hpE.1.symm).elim
    · exact absurd (hpE.2 e heD hep) hne
    · by_contra hne
      rw [← hpe] at hep hne
      have hpp : p ≠ p' := fun h => hne (by rw [h])
      have h1 : p ≠ f p' := (hZN (f p') (hfz p' hpA') p (hEN v hv p (hAE p hpA))).symm
      have h3 : p ≠ v := (ne_of_mem_of_not_mem hv (hED v hv p (hAE p hpA))).symm
      have h4 : f p' ≠ p' := hZN (f p') (hfz p' hpA') p' (hEN v hv p' (hAE p' hpA'))
      have h5 : f p' ≠ v := hZN (f p') (hfz p' hpA') v (hDN v hv)
      have h6 : p' ≠ v := (ne_of_mem_of_not_mem hv (hED v hv p' (hAE p' hpA'))).symm
      exact bridge_no_quad G hg (by simp [h1, hpp, h3, h4, h5, h6])
        hpE.1 hep.symm (hfa p' hpA').symm (bridge_mem_E.mp (hAE p' hpA')).1.symm
  have hprivD : ∀ d ∈ D, d ≠ v → ∃ q, q ∈ bridge_E G Ds d := by
    intro d hd hdv
    by_contra hcon
    push_neg at hcon
    have hcov : ∀ t ∈ bridge_E G D d,
        G.Adj y t ∨ ∃ p, (p ∈ bridge_A G D v ∧ p ≠ y) ∧ G.Adj (f p) t := by
      intro t ht
      have ht' := bridge_mem_E.mp ht
      have : ¬ ∀ e ∈ Ds, G.Adj e t → e = d := fun h => hcon t (bridge_mem_E.mpr ⟨ht'.1, h⟩)
      push_neg at this
      obtain ⟨e, he, het, hed⟩ := this
      rcases (hmemDs e).mp he with hey | ⟨heD, _⟩ | ⟨p, hpA, hpy, hpe⟩
      · left; rw [← hey]; exact het
      · exact absurd (ht'.2 e heD het) hed
      · right; exact ⟨p, ⟨hpA, hpy⟩, by rw [hpe]; exact het⟩
    obtain ⟨t0, ht0⟩ := (bridge_private_iff G hi hd).mp
      (((minimal_iff_private_edges G D).mp hD.1).2.2 d hd)
    have hdD := hDN d hd
    by_cases hyc : ∃ u ∈ bridge_E G D d, G.Adj y u
    · obtain ⟨u, hu, hyu⟩ := hyc
      have huE := bridge_mem_E.mp hu
      by_cases hsing : ∀ x, x ∈ bridge_E G D d ↔ x = u
      · exact hstar d hd hdv u hsing hyu.symm
      have hw' : ∃ w ∈ bridge_E G D d, w ≠ u := by
        by_contra h
        push_neg at h
        exact hsing (fun x => ⟨h x, fun hx => by rw [hx]; exact hu⟩)
      obtain ⟨w, hwE, hwu⟩ := hw'
      have hwE' := bridge_mem_E.mp hwE
      have huD := hED d hd u hu
      have hwD := hED d hd w hwE
      rcases hcov w hwE with hyw | ⟨p, ⟨hpA, hpy⟩, hfw⟩
      · have h1 : u ≠ y := (G.ne_of_adj hyu).symm
        have h3 : u ≠ d := (ne_of_mem_of_not_mem hd huD).symm
        have h4 : y ≠ w := G.ne_of_adj hyw
        have h5 : y ≠ d := (ne_of_mem_of_not_mem hd hyD).symm
        have h6 : w ≠ d := (ne_of_mem_of_not_mem hd hwD).symm
        exact bridge_no_quad G hg (by simp [h1, hwu.symm, h3, h4, h5, h6])
          huE.1 hyu.symm hyw hwE'.1.symm
      · have hpE := hAE p hpA
        have hpN := hEN v hv p hpE
        have hpD := hED v hv p hpE
        have hfZ := hfz p hpA
        have huN := hEN d hd u hu
        have hwN := hEN d hd w hwE
        have a1 : y ≠ u := G.ne_of_adj hyu
        have a2 : y ≠ d := (ne_of_mem_of_not_mem hd hyD).symm
        have a3 : y ≠ w := hEne v hv d hdv.symm y hy w hwE
        have a4 : y ≠ f p := (hZN _ hfZ y hyN).symm
        have a5 : y ≠ p := hpy.symm
        have a6 : y ≠ v := (ne_of_mem_of_not_mem hv hyD).symm
        have b1 : u ≠ d := (ne_of_mem_of_not_mem hd huD).symm
        have b2 : u ≠ w := hwu.symm
        have b3 : u ≠ f p := (hZN _ hfZ u huN).symm
        have b4 : u ≠ p := (hEne v hv d hdv.symm p hpE u hu).symm
        have b5 : u ≠ v := (ne_of_mem_of_not_mem hv huD).symm
        have c1 : d ≠ w := ne_of_mem_of_not_mem hd hwD
        have c2 : d ≠ f p := (hZN _ hfZ d hdD).symm
        have c3 : d ≠ p := ne_of_mem_of_not_mem hd hpD
        have d1 : w ≠ f p := (hZN _ hfZ w hwN).symm
        have d2 : w ≠ p := (hEne v hv d hdv.symm p hpE w hwE).symm
        have d3 : w ≠ v := (ne_of_mem_of_not_mem hv hwD).symm
        have e1 : f p ≠ p := hZN _ hfZ p hpN
        have e2 : f p ≠ v := hZN _ hfZ v (hDN v hv)
        have g1 : p ≠ v := (ne_of_mem_of_not_mem hv hpD).symm
        exact bridge_no_hept G hg
          (by simp [a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, c1, c2, c3, hdv, d1, d2, d3,
            e1, e2, g1])
          hyE.1 hyu huE.1.symm hwE'.1 hfw.symm (hfa p hpA).symm
          (bridge_mem_E.mp hpE).1.symm
    · push_neg at hyc
      have hcov' : ∀ u ∈ bridge_E G D d, ∃ p, (p ∈ bridge_A G D v ∧ p ≠ y) ∧ G.Adj (f p) u :=
        fun u hu => (hcov u hu).resolve_left (hyc u hu)
      choose! g hgA hgf using hcov'
      -- `A_d` is nonempty
      have hAd : (bridge_A G D d).Nonempty := by
        obtain ⟨⟨hpA, _⟩, _⟩ := And.intro (hgA t0 ht0) (hgf t0 ht0)
        exact ⟨t0, bridge_mem_A.mpr ⟨ht0, f (g t0), (hgf t0 ht0).symm, hfz _ hpA⟩⟩
      have hle := hmin D d hD hd hAd
      have hinj : Set.InjOn g (bridge_E G D d) := by
        intro u hu w hw hguw
        by_contra huw
        have hp := (hgA u hu).1
        have hfu := hgf u hu
        have hfw := hgf w hw
        rw [← hguw] at hfw
        have hZ := hfz _ hp
        have h1 : u ≠ f (g u) := (hZN _ hZ u (hEN d hd u hu)).symm
        have h3 : u ≠ d := (ne_of_mem_of_not_mem hd (hED d hd u hu)).symm
        have h4 : f (g u) ≠ w := hZN _ hZ w (hEN d hd w hw)
        have h5 : f (g u) ≠ d := hZN _ hZ d hdD
        have h6 : w ≠ d := (ne_of_mem_of_not_mem hd (hED d hd w hw)).symm
        exact bridge_no_quad G hg (by simp [h1, huw, h3, h4, h5, h6])
          (bridge_mem_E.mp hu).1 hfu.symm hfw (bridge_mem_E.mp hw).1.symm
      have hle2 : (bridge_E G D d).ncard ≤
          ({p | p ∈ bridge_A G D v ∧ p ≠ y} : Set V).ncard :=
        Set.ncard_le_ncard_of_injOn g (fun u hu => hgA u hu) hinj
      have hlt : ({p | p ∈ bridge_A G D v ∧ p ≠ y} : Set V).ncard < (bridge_E G D v).ncard := by
        refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
        refine (Set.ssubset_iff_of_subset ?_).mpr ⟨y, hy, fun h => h.2 rfl⟩
        intro p hp
        exact hAE p hp.1
      omega
  -- `Ds` is minimal
  have hminDs : IsMinIndepVeDominating G Ds := by
    refine (minimal_iff_private_edges G Ds).mpr ⟨hiDs, hvdDs, fun m hm => ?_⟩
    apply (bridge_private_iff G hiDs hm).mpr
    rcases (hmemDs m).mp hm with hmy | ⟨hmD, hmv⟩ | ⟨p, hpA, hpy, hpm⟩
    · rw [hmy]; exact hprivY
    · exact hprivD m hmD hmv
    · rw [← hpm]; exact hprivF p hpA hpy
  -- size contradiction
  have hcardEq := hw Ds D hminDs hD.1
  have hp0y : p0 ≠ y := hyp0.symm
  have hsub : insert y (insert (f p0) (D \ {v})) ⊆ Ds := by
    intro x hx
    rcases hx with hx | hx | ⟨hxD, hxv⟩
    · rw [hx]; exact hyDs
    · rw [hx]; exact hfDs p0 hp0 hp0y
    · exact hDDs x hxD hxv
  have hfp0 : f p0 ∉ D \ {v} := fun h => hfz p0 hp0 (hDN _ h.1)
  have hyins : y ∉ insert (f p0) (D \ {v}) := by
    rintro (h | ⟨h, _⟩)
    · exact hZN _ (hfz p0 hp0) y hyN h.symm
    · exact hyD h
  have k1 := Set.ncard_le_ncard hsub
  rw [Set.ncard_insert_of_notMem hyins, Set.ncard_insert_of_notMem hfp0] at k1
  have k2 := Set.ncard_sdiff_singleton_add_one hv
  omega

lemma bridge_A_empty [Fintype V] (G : SimpleGraph V) (hw : WellVeCovered G)
    (hg : 8 ≤ G.girth) {D : Set V} (hD : bridge_Best G D) {v p : V} (hv : v ∈ D) :
    p ∉ bridge_A G D v := by
  intro hp
  obtain ⟨⟨D₀, v₀⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun Dv : Set V × V => bridge_Best G Dv.1 ∧ Dv.2 ∈ Dv.1 ∧ (bridge_A G Dv.1 Dv.2).Nonempty)
    (fun Dv => (bridge_E G Dv.1 Dv.2).ncard) ⟨(D, v), hD, hv, p, hp⟩
  obtain ⟨hB₀, hv₀, hA₀⟩ := hmin.prop
  exact bridge_core G hw hg hB₀ hv₀ hA₀ (fun D' v' hB' hv' hA' =>
    not_lt.mp (hmin.not_lt (j := (D', v')) ⟨hB', hv', hA'⟩))

/-- Domination follows once every `A_v` is empty. -/
lemma bridge_dominating [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hw : WellVeCovered G) (hdeg : ∀ v, 1 ≤ G.degree v) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsMinIndepVeDominating G D) (hA : ∀ v ∈ D, ∀ p, p ∉ bridge_A G D v) :
    IsDominating G D := by
  have hi := hD.1
  have hvd := (bridge_veDom_iff G D).mp hD.2.1
  intro z
  by_contra hz'
  have hz : z ∉ bridge_N G D := fun h => hz' (bridge_mem_N.mp h)
  obtain ⟨q, hzq⟩ := (G.degree_pos_iff_exists_adj z).mp (hdeg z)
  have hqN : q ∈ bridge_N G D := (hvd z q hzq).resolve_left hz
  have hqD : q ∉ D := fun h => hz (bridge_mem_N.mpr ⟨q, h, Or.inr hzq.symm⟩)
  obtain ⟨d, hd, hdq⟩ := bridge_mem_N.mp hqN
  have hdq' : G.Adj d q := hdq.resolve_left (fun h => hqD (by rw [← h]; exact hd))
  obtain ⟨e, he, heq, hed⟩ : ∃ e ∈ D, G.Adj e q ∧ e ≠ d := by
    by_contra hcon
    push_neg at hcon
    exact hA d hd q (bridge_mem_A.mpr ⟨bridge_mem_E.mpr ⟨hdq', hcon⟩, z, hzq.symm, hz⟩)
  have hiD' : G.IsIndepSet (insert q {u ∈ D | ¬ G.Adj q u}) := by
    intro a ha b hb hab hadj
    rcases ha with ha | ⟨ha, haq⟩ <;> rcases hb with hb | ⟨hb, hbq⟩
    · exact hab (ha.trans hb.symm)
    · rw [ha] at hadj; exact hbq hadj
    · rw [hb] at hadj; exact haq hadj.symm
    · exact hi ha hb hab hadj
  have hout : ∀ x, x ∉ bridge_N G (insert q {u ∈ D | ¬ G.Adj q u}) → x ∈ bridge_N G D →
      ∃ c ∈ D, G.Adj q c ∧ x ∈ bridge_E G D c ∧ x ≠ q ∧ x ∉ D := by
    intro x hx hxN
    have hxq : x ≠ q := fun h => hx (bridge_mem_N.mpr ⟨q, Set.mem_insert _ _, Or.inl h.symm⟩)
    have hqx : ¬ G.Adj q x := fun h => hx (bridge_mem_N.mpr ⟨q, Set.mem_insert _ _, Or.inr h⟩)
    have hkeep : ∀ c ∈ D, ClosedAdjacent G c x → G.Adj q c := by
      intro c hc hcx
      by_contra hqc
      exact hx (bridge_mem_N.mpr ⟨c, Set.mem_insert_of_mem _ ⟨hc, hqc⟩, hcx⟩)
    have hxD : x ∉ D := fun h => hqx (hkeep x h (Or.inl rfl))
    obtain ⟨c, hc, hcx⟩ := bridge_mem_N.mp hxN
    have hqc := hkeep c hc hcx
    have hcx' : G.Adj c x := hcx.resolve_left (fun h => hxD (by rw [← h]; exact hc))
    refine ⟨c, hc, hqc, bridge_mem_E.mpr ⟨hcx', fun e' he' hex => ?_⟩, hxq, hxD⟩
    by_contra hec
    have hqe := hkeep e' he' (Or.inr hex)
    have h1 : c ≠ x := ne_of_mem_of_not_mem hc hxD
    have h3 : c ≠ q := ne_of_mem_of_not_mem hc hqD
    have h4 : x ≠ e' := (ne_of_mem_of_not_mem he' hxD).symm
    have h5 : e' ≠ q := ne_of_mem_of_not_mem he' hqD
    exact bridge_no_quad G hg (by simp [h1, Ne.symm hec, h3, h4, hxq, h5])
      hqc hcx' hex.symm hqe.symm
  have hhalf : ∀ a b, G.Adj a b → a ∉ bridge_N G (insert q {u ∈ D | ¬ G.Adj q u}) →
      b ∉ bridge_N G (insert q {u ∈ D | ¬ G.Adj q u}) → a ∈ bridge_N G D → False := by
    intro a b hab ha hb haN
    obtain ⟨c, hc, hqc, haE, haq, haD⟩ := hout a ha haN
    by_cases hbN : b ∈ bridge_N G D
    · obtain ⟨c', hc', hqc', hbE, hbq, hbD⟩ := hout b hb hbN
      by_cases hcc : c' = c
      · rw [hcc] at hbE
        exact no_triangle G hg (bridge_mem_E.mp haE).1 hab (bridge_mem_E.mp hbE).1.symm
      · have h1 : c ≠ a := ne_of_mem_of_not_mem hc haD
        have h2 : c ≠ b := ne_of_mem_of_not_mem hc hbD
        have h4 : c ≠ q := ne_of_mem_of_not_mem hc hqD
        have h5 : a ≠ b := G.ne_of_adj hab
        have h6 : a ≠ c' := (ne_of_mem_of_not_mem hc' haD).symm
        have h7 : b ≠ c' := (ne_of_mem_of_not_mem hc' hbD).symm
        have h8 : c' ≠ q := ne_of_mem_of_not_mem hc' hqD
        exact no_pentagon G hg (by simp [h1, h2, Ne.symm hcc, h4, h5, h6, haq, h7, hbq, h8])
          hqc (bridge_mem_E.mp haE).1 hab (bridge_mem_E.mp hbE).1.symm hqc'.symm
    · exact hA c hc a (bridge_mem_A.mpr ⟨haE, b, hab, hbN⟩)
  have hvdD' : IsVeDominating G (insert q {u ∈ D | ¬ G.Adj q u}) := by
    apply (bridge_veDom_iff G _).mpr
    intro a b hab
    by_contra hcon
    push_neg at hcon
    rcases hvd a b hab with haN | hbN
    · exact hhalf a b hab hcon.1 hcon.2 haN
    · exact hhalf b a hab.symm hcon.2 hcon.1 hbN
  have h1 := common_size_le G hw hD hiD' hvdD'
  have hsub : insert q {u ∈ D | ¬ G.Adj q u} ⊆ insert q ((D \ {d}) \ {e}) := by
    rintro x (hx | ⟨hxD, hqx⟩)
    · exact Or.inl hx
    · refine Or.inr ⟨⟨hxD, fun h => hqx ?_⟩, fun h => hqx ?_⟩
      · rw [Set.mem_singleton_iff.mp h]; exact hdq'.symm
      · rw [Set.mem_singleton_iff.mp h]; exact heq.symm
  have h2 := Set.ncard_le_ncard hsub
  have h3 := Set.ncard_insert_le q ((D \ {d}) \ {e})
  have h4 := Set.ncard_sdiff_singleton_add_one (show e ∈ D \ {d} from ⟨he, hed⟩)
  have h5 := Set.ncard_sdiff_singleton_add_one hd
  omega

/-- Appendix: the domination bridge. -/
lemma domination_bridge [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hw : WellVeCovered G) (hdeg : ∀ v, 1 ≤ G.degree v) (hg : 8 ≤ G.girth) :
    ∃ D, IsMinIndepVeDominating G D ∧ IsDominating G D := by
  obtain ⟨D, hD⟩ := bridge_exists_best G
  exact ⟨D, hD.1, bridge_dominating G hw hdeg hg hD.1
    (fun v hv p => bridge_A_empty G hw hg hD hv)⟩

/-- Appendix: an independent dominating set of the common size is efficient. -/
lemma common_size_dominating_efficient [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hw : WellVeCovered G) (hg : 8 ≤ G.girth)
    {D E : Set V} (hD : IsMinIndepVeDominating G D)
    (hi : G.IsIndepSet E) (hd : IsDominating G E) (hc : E.ncard = D.ncard) :
    IsEfficientDominating G E := by
  classical
  intro x
  obtain ⟨d, hdE, hdx⟩ := hd x
  refine ⟨d, ⟨hdE, hdx⟩, ?_⟩
  rintro e ⟨he, hex⟩
  by_contra hed
  have hxd : G.Adj x d := by
    rcases hdx with rfl | h
    · rcases hex with rfl | hex
      · exact False.elim (hed rfl)
      · exact False.elim (hi he hdE hed hex)
    · exact h.symm
  have hxe : G.Adj x e := by
    rcases hex with rfl | h
    · exact False.elim (hi he hdE hed hxd)
    · exact h.symm
  let U : Set V := {u ∈ E | G.Adj x u}
  let F : Set V := insert x (E \ U)
  have hU : U ⊆ E := fun _ h => h.1
  have htwo : 2 ≤ U.ncard := by
    have hsub : ({e, d} : Set V) ⊆ U := by
      intro u hu
      rcases hu with rfl | rfl
      · exact ⟨he, hxe⟩
      · exact ⟨hdE, hxd⟩
    simpa [Set.ncard_pair hed] using Set.ncard_le_ncard hsub
  have hxE : x ∉ E := by
    intro hx
    exact hi hx hdE hxd.ne hxd
  have hF : G.IsIndepSet F ∧ IsVeDominating G F := by
    have heq : E \ U = {u ∈ E | ¬ G.Adj x u} := by
      ext u
      simp only [U, Set.mem_sdiff, Set.mem_ofPred_eq]
      tauto
    simpa only [F, heq] using common_neighbor_replacement G hg hi hd x
  have hsize : F.ncard < E.ncard := by
    have hsum := Set.ncard_sdiff_add_ncard_of_subset hU
    have hx : x ∉ E \ U := fun h => hxE h.1
    have hfcard : F.ncard = (E \ U).ncard + 1 := Set.ncard_insert_of_notMem hx
    omega
  have hle := common_size_le G hw hD hF.1 hF.2
  omega

lemma exists_efficient [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hw : WellVeCovered G) (hdeg : ∀ v, 2 ≤ G.degree v) (hg : 8 ≤ G.girth) :
    ∃ D, IsEfficientDominating G D ∧ IsMinIndepVeDominating G D := by
  obtain ⟨D, hmin, hdom⟩ := domination_bridge G hw (fun v => by have := hdeg v; omega) hg
  exact ⟨D, common_size_dominating_efficient G hw hg hmin hmin.1 hdom rfl, hmin⟩

lemma lowcenter_no_quad (G : SimpleGraph V) (hg : 8 ≤ G.girth) {a b c d : V}
    (hn : [b, c, d, a].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hda : G.Adj d a) : False := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      simpa [w] using hn
    · simp [w]
  have := G.girth_le_length hw
  simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

lemma lowcenter_no_hex (G : SimpleGraph V) (hg : 8 ≤ G.girth) {a b c d e f : V}
    (hn : [b, c, d, e, f, a].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hde : G.Adj d e) (hef : G.Adj e f) (hfa : G.Adj f a) : False := by
  let w : G.Walk a a :=
    .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfa .nil)))))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      simpa [w] using hn
    · simp [w]
  have := G.girth_le_length hw
  simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

lemma lowcenter_no_hept (G : SimpleGraph V) (hg : 8 ≤ G.girth) {a b c d e f g : V}
    (hn : [b, c, d, e, f, g, a].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hde : G.Adj d e) (hef : G.Adj e f) (hfg : G.Adj f g)
    (hga : G.Adj g a) : False := by
  let w : G.Walk a a :=
    .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfg (.cons hga .nil))))))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      simpa [w] using hn
    · simp [w]
  have := G.girth_le_length hw
  simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

lemma lowcenter_center_eq (G : SimpleGraph V) {D : Set V} (hD : IsEfficientDominating G D)
    {p q v : V} (hp : p ∈ D) (hq : q ∈ D) (hpv : G.Adj p v) (hqv : G.Adj q v) : p = q :=
  (hD v).unique ⟨hp, Or.inr hpv⟩ ⟨hq, Or.inr hqv⟩

lemma lowcenter_ne_center (G : SimpleGraph V) {D : Set V} (hD : IsEfficientDominating G D)
    {p q v : V} (hp : p ∈ D) (hpv : G.Adj p v) (hq : q ∈ D) : v ≠ q := by
  rintro rfl
  exact efficient_independent G hD hp hq hpv.ne hpv

lemma lowcenter_bne (G : SimpleGraph V) {D : Set V} (hD : IsEfficientDominating G D)
    {p q u v : V} (hp : p ∈ D) (hq : q ∈ D) (hpq : p ≠ q) (hpu : G.Adj p u)
    (hqv : G.Adj q v) : u ≠ v := by
  rintro rfl
  exact hpq (lowcenter_center_eq G hD hp hq hpu hqv)

lemma lowcenter_other [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (h2 : 2 ≤ G.degree v) (p : V) : ∃ r, G.Adj v r ∧ r ≠ p := by
  classical
  by_contra hcon
  push_neg at hcon
  have hsub : G.neighborFinset v ⊆ {p} := by
    intro r hr
    rw [SimpleGraph.mem_neighborFinset] at hr
    simpa using hcon r hr
  have := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at this
  simp at this
  omega

lemma lowcenter_third [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (h3 : 3 ≤ G.degree v) (p q : V) : ∃ r, G.Adj v r ∧ r ≠ p ∧ r ≠ q := by
  classical
  by_contra hcon
  push_neg at hcon
  have hsub : G.neighborFinset v ⊆ {p, q} := by
    intro r hr
    rw [SimpleGraph.mem_neighborFinset] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hrp : r = p
    · exact Or.inl hrp
    · exact Or.inr (hcon r hr hrp)
  have := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at this
  have h2 : ({p, q} : Finset V).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  omega

lemma lowcenter_deg_le_two [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {h : V}
    (P Q : V → Prop) (hPQ : ∀ u, G.Adj h u → P u ∨ Q u)
    (hP : ∀ u v, G.Adj h u → G.Adj h v → P u → P v → u = v)
    (hQ : ∀ u v, G.Adj h u → G.Adj h v → Q u → Q v → u = v) : G.degree h ≤ 2 := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, ∀ u, G.Adj h u → P u → u = p := by
    by_cases hex : ∃ u, G.Adj h u ∧ P u
    · obtain ⟨u₀, h₀, p₀⟩ := hex
      exact ⟨u₀, fun u hu pu => hP u u₀ hu h₀ pu p₀⟩
    · push_neg at hex
      exact ⟨h, fun u hu pu => absurd pu (hex u hu)⟩
  obtain ⟨q, hq⟩ : ∃ q, ∀ u, G.Adj h u → Q u → u = q := by
    by_cases hex : ∃ u, G.Adj h u ∧ Q u
    · obtain ⟨u₀, h₀, q₀⟩ := hex
      exact ⟨u₀, fun u hu qu => hQ u u₀ hu h₀ qu q₀⟩
    · push_neg at hex
      exact ⟨h, fun u hu qu => absurd qu (hex u hu)⟩
  have hsub : G.neighborFinset h ⊆ {p, q} := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hPQ u hu with h1 | h1
    · exact Or.inl (hp u hu h1)
    · exact Or.inr (hq u hu h1)
  have := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at this
  exact this.trans ((Finset.card_insert_le _ _).trans (by simp))

/-- At most one edge joins two distinct blocks. -/
lemma lowcenter_unique_edge (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {h j u u' v v' : V} (hh : h ∈ D) (hj : j ∈ D)
    (hhj : h ≠ j) (hu : G.Adj h u) (hu' : G.Adj h u') (hv : G.Adj j v) (hv' : G.Adj j v')
    (e1 : G.Adj u v) (e2 : G.Adj u' v') : u = u' ∧ v = v' := by
  have huv' : u ≠ v' := lowcenter_bne G hD hh hj hhj hu hv'
  have hu'v : u' ≠ v := lowcenter_bne G hD hh hj hhj hu' hv
  have huj : u ≠ j := lowcenter_ne_center G hD hh hu hj
  have hu'j : u' ≠ j := lowcenter_ne_center G hD hh hu' hj
  have hvh : v ≠ h := lowcenter_ne_center G hD hj hv hh
  have hv'h : v' ≠ h := lowcenter_ne_center G hD hj hv' hh
  have n1 := e1.ne
  have n2 := e2.ne
  have n3 := hu.ne
  have n4 := hu'.ne
  have n5 := hv.ne
  have n6 := hv'.ne
  by_cases huu : u = u'
  · refine ⟨huu, ?_⟩
    rw [← huu] at e2 n2
    by_contra hvv
    exact lowcenter_no_quad G hg (a := u) (b := v) (c := j) (d := v')
      (by simp [n5, n5.symm, hvv, Ne.symm hvv, n1, n1.symm, n6, n6.symm, huj, huj.symm,
        huv', huv'.symm]) e1 hv.symm hv' e2.symm
  · by_cases hvv : v = v'
    · rw [← hvv] at e2
      exact (lowcenter_no_quad G hg (a := u) (b := v) (c := u') (d := h)
        (by simp [hu'v, hu'v.symm, hvh, hvh.symm, n1, n1.symm, n4, n4.symm, huu,
          Ne.symm huu, n3, n3.symm]) e1 e2.symm hu'.symm hu).elim
    · exact (lowcenter_no_hex G hg (a := u) (b := v) (c := j) (d := v') (e := u') (f := h)
        (by simp [n5, n5.symm, hvv, Ne.symm hvv, hu'v, hu'v.symm, hvh, hvh.symm, n1, n1.symm,
          n6, n6.symm, hu'j, hu'j.symm, hhj, hhj.symm, huj, huj.symm, n2, n2.symm, hv'h,
          hv'h.symm, huv', huv'.symm, n4, n4.symm, huu, Ne.symm huu, n3, n3.symm])
        e1 hv.symm hv' e2.symm hu'.symm hu).elim

/-- An edge `x w` from `C_e` to `C_f` would close a five- or seven-cycle through `d`. -/
lemma lowcenter_cross (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {d e f a b x y w : V} (hd : d ∈ D) (he : e ∈ D)
    (hf : f ∈ D) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hda : G.Adj d a) (hdb : G.Adj d b) (hab : a ≠ b) (hex : G.Adj e x) (hfy : G.Adj f y)
    (hfw : G.Adj f w) (hax : G.Adj a x) (hby : G.Adj b y) (hxw : G.Adj x w) : False := by
  have n1 := hda.ne
  have n2 := hdb.ne
  have n4 := hfy.ne
  have n5 := hfw.ne
  have n6 := hax.ne
  have n7 := hby.ne
  have n8 := hxw.ne
  have hay : a ≠ y := lowcenter_bne G hD hd hf hdf hda hfy
  have haw : a ≠ w := lowcenter_bne G hD hd hf hdf hda hfw
  have hbx : b ≠ x := lowcenter_bne G hD hd he hde hdb hex
  have hbw : b ≠ w := lowcenter_bne G hD hd hf hdf hdb hfw
  have hxy : x ≠ y := lowcenter_bne G hD he hf hef hex hfy
  have hyd : y ≠ d := lowcenter_ne_center G hD hf hfy hd
  have hxd : x ≠ d := lowcenter_ne_center G hD he hex hd
  have hwd : w ≠ d := lowcenter_ne_center G hD hf hfw hd
  have haf : a ≠ f := lowcenter_ne_center G hD hd hda hf
  have hbf : b ≠ f := lowcenter_ne_center G hD hd hdb hf
  have hxf : x ≠ f := lowcenter_ne_center G hD he hex hf
  by_cases hwy : w = y
  · rw [hwy] at hxw
    exact no_pentagon G hg (a := x) (b := a) (c := d) (d := b) (e := y)
      (by simp [n1, n1.symm, hab, hab.symm, hay, hay.symm, n6, n6.symm, n2, n2.symm, hyd,
        hyd.symm, hxd, hxd.symm, n7, n7.symm, hbx, hbx.symm, hxy, hxy.symm])
      hax.symm hda.symm hdb hby hxw.symm
  · exact lowcenter_no_hept G hg (a := x) (b := a) (c := d) (d := b) (e := y) (f := f) (g := w)
      (by simp [n1, n1.symm, hab, hab.symm, hay, hay.symm, n6, n6.symm, n2, n2.symm, hyd,
        hyd.symm, hxd, hxd.symm, n7, n7.symm, hbx, hbx.symm, hxy, hxy.symm, haf, haf.symm,
        haw, haw.symm, hdf, hdf.symm, hwd, hwd.symm, hbf, hbf.symm, hbw, hbw.symm, n4,
        n4.symm, hwy, Ne.symm hwy, n5, n5.symm, hxf, hxf.symm, n8, n8.symm])
      hax.symm hda.symm hdb hby hfy.symm hfw hxw.symm

/-- The pair `{a, z}` cannot both meet a third block: a five- or seven-cycle. -/
lemma lowcenter_clash (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {p q h a x z u₁ u₂ : V} (hp : p ∈ D) (hq : q ∈ D)
    (hh : h ∈ D) (hpq : p ≠ q) (hph : p ≠ h) (hqh : q ≠ h)
    (hpa : G.Adj p a) (hqx : G.Adj q x) (hqz : G.Adj q z) (hxz : x ≠ z) (hax : G.Adj a x)
    (hu₁ : G.Adj h u₁) (hu₂ : G.Adj h u₂) (hau : G.Adj a u₁) (hzu : G.Adj z u₂) : False := by
  have n1 := hax.ne
  have n2 := hqx.ne
  have n3 := hqz.ne
  have n4 := hzu.ne
  have n5 := hau.ne
  have n6 := hu₁.ne
  have n7 := hu₂.ne
  have haq : a ≠ q := lowcenter_ne_center G hD hp hpa hq
  have hah : a ≠ h := lowcenter_ne_center G hD hp hpa hh
  have haz : a ≠ z := lowcenter_bne G hD hp hq hpq hpa hqz
  have hau₂ : a ≠ u₂ := lowcenter_bne G hD hp hh hph hpa hu₂
  have hxh : x ≠ h := lowcenter_ne_center G hD hq hqx hh
  have hxu₁ : x ≠ u₁ := lowcenter_bne G hD hq hh hqh hqx hu₁
  have hxu₂ : x ≠ u₂ := lowcenter_bne G hD hq hh hqh hqx hu₂
  have hzh : z ≠ h := lowcenter_ne_center G hD hq hqz hh
  have hzu₁ : z ≠ u₁ := lowcenter_bne G hD hq hh hqh hqz hu₁
  have hu₁q : u₁ ≠ q := lowcenter_ne_center G hD hh hu₁ hq
  have hu₂q : u₂ ≠ q := lowcenter_ne_center G hD hh hu₂ hq
  by_cases h12 : u₁ = u₂
  · rw [← h12] at hzu
    exact no_pentagon G hg (a := a) (b := x) (c := q) (d := z) (e := u₁)
      (by simp [n2, n2.symm, hxz, hxz.symm, hxu₁, hxu₁.symm, n1, n1.symm, n3, n3.symm, hu₁q,
        hu₁q.symm, haq, haq.symm, hzu₁, hzu₁.symm, haz, haz.symm, n5, n5.symm])
      hax hqx.symm hqz hzu hau.symm
  · exact lowcenter_no_hept G hg (a := a) (b := x) (c := q) (d := z) (e := u₂) (f := h)
      (g := u₁)
      (by simp [n2, n2.symm, hxz, hxz.symm, hxu₁, hxu₁.symm, n1, n1.symm, n3, n3.symm, hu₁q,
        hu₁q.symm, haq, haq.symm, hzu₁, hzu₁.symm, haz, haz.symm, n5, n5.symm, hxu₂,
        hxu₂.symm, hxh, hxh.symm, hu₂q, hu₂q.symm, hqh, hqh.symm, n4, n4.symm, hzh,
        hzh.symm, n7, n7.symm, h12, Ne.symm h12, hau₂, hau₂.symm, n6, n6.symm, hah,
        hah.symm])
      hax hqx.symm hqz hzu hu₂.symm hu₁ hau.symm

/-- Appendix: an efficient dominating set has a degree-two center. -/
lemma low_center [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hw : WellVeCovered G)
    (hdeg : ∀ v, 2 ≤ G.degree v) (hg : 8 ≤ G.girth)
    {D : Set V} (hD : IsEfficientDominating G D) :
    ∃ r ∈ D, G.degree r = 2 := by
  classical
  by_contra hcon
  push_neg at hcon
  have h3 : ∀ r ∈ D, 3 ≤ G.degree r := fun r hr => by
    have := hdeg r
    have := hcon r hr
    omega
  have hout : ∀ p v, p ∈ D → G.Adj p v → ∃ x, G.Adj v x ∧ x ∉ D := by
    intro p v hp hpv
    obtain ⟨x, hvx, hxp⟩ := lowcenter_other G (hdeg v) p
    exact ⟨x, hvx, fun hx => hxp (lowcenter_center_eq G hD hx hp hvx.symm hpv)⟩
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨d, ⟨hdD, -⟩, -⟩ := hD v₀
  obtain ⟨a, hda, -, -⟩ := lowcenter_third G (h3 d hdD) d d
  obtain ⟨b, hdb, hba, -⟩ := lowcenter_third G (h3 d hdD) a a
  have hab : a ≠ b := hba.symm
  obtain ⟨x, hax, hxD⟩ := hout d a hdD hda
  obtain ⟨y, hby, hyD⟩ := hout d b hdD hdb
  obtain ⟨e, ⟨heD, hex⟩, -⟩ := hD x
  replace hex : G.Adj e x := hex.resolve_left (fun h => hxD (h ▸ heD))
  obtain ⟨f, ⟨hfD, hfy⟩, -⟩ := hD y
  replace hfy : G.Adj f y := hfy.resolve_left (fun h => hyD (h ▸ hfD))
  have hde : d ≠ e := fun h => no_triangle G hg hda hax (h ▸ hex).symm
  have hdf : d ≠ f := fun h => no_triangle G hg hdb hby (h ▸ hfy).symm
  have hef : e ≠ f := by
    intro h
    exact hab (lowcenter_unique_edge G hg hD hdD heD hde hda hdb hex (h ▸ hfy) hax hby).1
  have hxCf : ∀ w, G.Adj f w → ¬ G.Adj x w := fun w hfw hxw =>
    lowcenter_cross G hg hD hdD heD hfD hde hdf hef hda hdb hab hex hfy hfw hax hby hxw
  have hyCe : ∀ z, G.Adj e z → ¬ G.Adj y z := fun z hez hyz =>
    lowcenter_cross G hg hD hdD hfD heD hdf hde hef.symm hdb hda hab.symm hfy hex hez hby hax
      hyz
  obtain ⟨z, w, hez, hfw, hzx, hwy, hzw, hdom⟩ : ∃ z w, G.Adj e z ∧ G.Adj f w ∧ z ≠ x ∧
      w ≠ y ∧ ¬ G.Adj z w ∧
      ∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = z ∨ v = w := by
    by_cases hE : ∃ u v, G.Adj e u ∧ G.Adj f v ∧ G.Adj u v
    · obtain ⟨z₀, w₀, hez₀, hfw₀, hzw₀⟩ := hE
      have hz₀x : z₀ ≠ x := by
        intro h
        exact hxCf w₀ hfw₀ (h ▸ hzw₀)
      obtain ⟨w, hfw, hwy, hww₀⟩ := lowcenter_third G (h3 f hfD) y w₀
      refine ⟨z₀, w, hez₀, hfw, hz₀x, hwy, ?_, ?_⟩
      · intro hzw
        exact hww₀ (lowcenter_unique_edge G hg hD heD hfD hef hez₀ hez₀ hfw hfw₀ hzw hzw₀).2
      · intro u v heu hfv huv
        exact Or.inl (lowcenter_unique_edge G hg hD heD hfD hef heu hez₀ hfv hfw₀ huv hzw₀).1
    · push_neg at hE
      obtain ⟨z, hez, hzx, -⟩ := lowcenter_third G (h3 e heD) x x
      obtain ⟨w, hfw, hwy, -⟩ := lowcenter_third G (h3 f hfD) y y
      exact ⟨z, w, hez, hfw, hzx, hwy, hE z w hez hfw,
        fun u v heu hfv huv => absurd huv (hE u v heu hfv)⟩
  have haz : a ≠ z := lowcenter_bne G hD hdD heD hde hda hez
  have haw : a ≠ w := lowcenter_bne G hD hdD hfD hdf hda hfw
  have hbz : b ≠ z := lowcenter_bne G hD hdD heD hde hdb hez
  have hbw : b ≠ w := lowcenter_bne G hD hdD hfD hdf hdb hfw
  have hzw' : z ≠ w := lowcenter_bne G hD heD hfD hef hez hfw
  -- the inserted vertices and their centers
  have hTcen : ∀ t, (t = a ∨ t = b ∨ t = z ∨ t = w) → ∀ r ∈ D, G.Adj r t →
      r = d ∨ r = e ∨ r = f := by
    intro t ht r hr hrt
    rcases ht with h | h | h | h <;> subst h
    · exact Or.inl (lowcenter_center_eq G hD hr hdD hrt hda)
    · exact Or.inl (lowcenter_center_eq G hD hr hdD hrt hdb)
    · exact Or.inr (Or.inl (lowcenter_center_eq G hD hr heD hrt hez))
    · exact Or.inr (Or.inr (lowcenter_center_eq G hD hr hfD hrt hfw))
  have hTD : ∀ t, (t = a ∨ t = b ∨ t = z ∨ t = w) → t ∉ D := by
    intro t ht htD
    rcases ht with h | h | h | h <;> subst h
    · exact lowcenter_ne_center G hD hdD hda htD rfl
    · exact lowcenter_ne_center G hD hdD hdb htD rfl
    · exact lowcenter_ne_center G hD heD hez htD rfl
    · exact lowcenter_ne_center G hD hfD hfw htD rfl
  have nab : ¬ G.Adj a b := fun h => no_triangle G hg hda h hdb.symm
  have naz : ¬ G.Adj a z := fun h =>
    hzx (lowcenter_unique_edge G hg hD hdD heD hde hda hda hez hex h hax).2
  have naw : ¬ G.Adj a w := fun h =>
    hab (lowcenter_unique_edge G hg hD hdD hfD hdf hda hdb hfw hfy h hby).1
  have nbz : ¬ G.Adj b z := fun h =>
    hab (lowcenter_unique_edge G hg hD hdD heD hde hdb hda hez hex h hax).1.symm
  have nbw : ¬ G.Adj b w := fun h =>
    hwy (lowcenter_unique_edge G hg hD hdD hfD hdf hdb hdb hfw hfy h hby).2
  have hTT : ∀ s t, (s = a ∨ s = b ∨ s = z ∨ s = w) → (t = a ∨ t = b ∨ t = z ∨ t = w) →
      ¬ G.Adj s t := by
    intro s t hs ht
    rcases hs with hs | hs | hs | hs <;> rcases ht with ht | ht | ht | ht <;>
      subst hs <;> subst ht <;>
      first
      | exact G.irrefl
      | exact nab | exact naz | exact naw | exact nbz | exact nbw | exact hzw
      | exact fun h => nab h.symm | exact fun h => naz h.symm | exact fun h => naw h.symm
      | exact fun h => nbz h.symm | exact fun h => nbw h.symm | exact fun h => hzw h.symm
  -- the new set
  obtain ⟨S, hS⟩ : ∃ S : Set V, S = (D \ {d, e, f}) ∪ {a, b, z, w} := ⟨_, rfl⟩
  have hmemS : ∀ s, s ∈ S ↔ (s ∈ D ∧ s ≠ d ∧ s ≠ e ∧ s ≠ f) ∨
      (s = a ∨ s = b ∨ s = z ∨ s = w) := by
    intro s
    rw [hS]
    simp only [Set.mem_union, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have haS : a ∈ S := (hmemS a).mpr (Or.inr (Or.inl rfl))
  have hbS : b ∈ S := (hmemS b).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hzS : z ∈ S := (hmemS z).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hwS : w ∈ S := (hmemS w).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hSind : G.IsIndepSet S := by
    intro s hs t ht hst hadj
    rcases (hmemS s).mp hs with ⟨hsD, hsd, hse, hsf⟩ | hsT <;>
      rcases (hmemS t).mp ht with ⟨htD, htd, hte, htf⟩ | htT
    · exact efficient_independent G hD hsD htD hst hadj
    · rcases hTcen t htT s hsD hadj with h | h | h
      · exact hsd h
      · exact hse h
      · exact hsf h
    · rcases hTcen s hsT t htD hadj.symm with h | h | h
      · exact htd h
      · exact hte h
      · exact htf h
    · exact hTT s t hsT htT hadj
  have hSdom : IsVeDominating G S := by
    intro u v huv
    obtain ⟨cu, ⟨hcuD, hcu⟩, -⟩ := hD u
    obtain ⟨cv, ⟨hcvD, hcv⟩, -⟩ := hD v
    by_cases hcuR : cu = d ∨ cu = e ∨ cu = f
    swap
    · simp only [not_or] at hcuR
      refine ⟨cu, (hmemS cu).mpr (Or.inl ⟨hcuD, hcuR.1, hcuR.2.1, hcuR.2.2⟩), ?_⟩
      rcases hcu with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    by_cases hcvR : cv = d ∨ cv = e ∨ cv = f
    swap
    · simp only [not_or] at hcvR
      refine ⟨cv, (hmemS cv).mpr (Or.inl ⟨hcvD, hcvR.1, hcvR.2.1, hcvR.2.2⟩), ?_⟩
      rcases hcv with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    rcases hcu with hcu | hcu
    · subst hcu
      rcases hcuR with h | h | h <;> subst h
      · exact ⟨a, haS, Or.inr (Or.inr (Or.inl hda.symm))⟩
      · exact ⟨z, hzS, Or.inr (Or.inr (Or.inl hez.symm))⟩
      · exact ⟨w, hwS, Or.inr (Or.inr (Or.inl hfw.symm))⟩
    rcases hcv with hcv | hcv
    · subst hcv
      rcases hcvR with h | h | h <;> subst h
      · exact ⟨a, haS, Or.inr (Or.inr (Or.inr hda.symm))⟩
      · exact ⟨z, hzS, Or.inr (Or.inr (Or.inr hez.symm))⟩
      · exact ⟨w, hwS, Or.inr (Or.inr (Or.inr hfw.symm))⟩
    rcases hcuR with h1 | h1 | h1 <;> rcases hcvR with h2 | h2 | h2 <;> subst h1 <;> subst h2
    · exact (no_triangle G hg hcu huv hcv.symm).elim
    · obtain ⟨h1, -⟩ := lowcenter_unique_edge G hg hD hdD heD hde hcu hda hcv hex huv hax
      exact ⟨a, haS, Or.inl h1.symm⟩
    · obtain ⟨h1, -⟩ := lowcenter_unique_edge G hg hD hdD hfD hdf hcu hdb hcv hfy huv hby
      exact ⟨b, hbS, Or.inl h1.symm⟩
    · obtain ⟨h1, -⟩ :=
        lowcenter_unique_edge G hg hD hdD heD hde hcv hda hcu hex huv.symm hax
      exact ⟨a, haS, Or.inr (Or.inl h1.symm)⟩
    · exact (no_triangle G hg hcu huv hcv.symm).elim
    · rcases hdom u v hcu hcv huv with h | h
      · exact ⟨z, hzS, Or.inl h.symm⟩
      · exact ⟨w, hwS, Or.inr (Or.inl h.symm)⟩
    · obtain ⟨h1, -⟩ :=
        lowcenter_unique_edge G hg hD hdD hfD hdf hcv hdb hcu hfy huv.symm hby
      exact ⟨b, hbS, Or.inr (Or.inl h1.symm)⟩
    · rcases hdom v u hcv hcu huv.symm with h | h
      · exact ⟨z, hzS, Or.inr (Or.inl h.symm)⟩
      · exact ⟨w, hwS, Or.inl h.symm⟩
    · exact (no_triangle G hg hcu huv hcv.symm).elim
  -- private edges
  have hpriv : ∀ s p, s ∈ S → G.Adj s p → p ∉ S → (∀ t ∈ S, G.Adj t p → t = s) →
      ∃ a' b', IsPrivateEdge G S s a' b' := by
    intro s p hs hsp hpS hp
    refine ⟨s, p, hsp, Or.inl rfl, ?_⟩
    intro t ht hdom
    rcases hdom with h | h | h | h
    · exact h
    · exact absurd (h ▸ ht) hpS
    · exact absurd h (hSind ht hs h.ne)
    · exact hp t ht h
  have hcS : ∀ c ∈ D, (c = d ∨ c = e ∨ c = f) → c ∉ S := by
    intro c hc hc' hcS
    rcases (hmemS c).mp hcS with ⟨-, h1, h2, h3⟩ | hT
    · rcases hc' with h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
    · exact hTD c hT hc
  have hmin : IsMinIndepVeDominating G S := by
    refine (minimal_iff_private_edges G S).mpr ⟨hSind, hSdom, ?_⟩
    intro s hs
    rcases (hmemS s).mp hs with ⟨hrD, hrd, hre, hrf⟩ | hT
    · -- a retained center keeps a private edge
      have hret : ∃ u, G.Adj s u ∧ ∀ t, (t = a ∨ t = b ∨ t = z ∨ t = w) → ¬ G.Adj t u := by
        by_contra hno
        push_neg at hno
        have uab : ∀ u v, G.Adj s u → G.Adj s v → (G.Adj a u ∨ G.Adj b u) →
            (G.Adj a v ∨ G.Adj b v) → u = v := by
          intro u v hu hv hu' hv'
          rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
          · exact (lowcenter_unique_edge G hg hD hdD hrD (Ne.symm hrd) hda hda hu hv hu' hv').2
          · exact (lowcenter_unique_edge G hg hD hdD hrD (Ne.symm hrd) hda hdb hu hv hu' hv').2
          · exact (lowcenter_unique_edge G hg hD hdD hrD (Ne.symm hrd) hdb hda hu hv hu' hv').2
          · exact (lowcenter_unique_edge G hg hD hdD hrD (Ne.symm hrd) hdb hdb hu hv hu' hv').2
        have uz : ∀ u v, G.Adj s u → G.Adj s v → G.Adj z u → G.Adj z v → u = v :=
          fun u v hu hv hu' hv' =>
            (lowcenter_unique_edge G hg hD heD hrD (Ne.symm hre) hez hez hu hv hu' hv').2
        have uw : ∀ u v, G.Adj s u → G.Adj s v → G.Adj w u → G.Adj w v → u = v :=
          fun u v hu hv hu' hv' =>
            (lowcenter_unique_edge G hg hD hfD hrD (Ne.symm hrf) hfw hfw hu hv hu' hv').2
        have hle : G.degree s ≤ 2 := by
          by_cases hA : ∃ u₁, G.Adj s u₁ ∧ G.Adj a u₁
          · obtain ⟨u₁, hru₁, hau₁⟩ := hA
            refine lowcenter_deg_le_two G (fun u => G.Adj a u ∨ G.Adj b u) (fun u => G.Adj w u)
              ?_ uab uw
            intro u hu
            obtain ⟨t, ht, htu⟩ := hno u hu
            rcases ht with h | h | h | h <;> subst h
            · exact Or.inl (Or.inl htu)
            · exact Or.inl (Or.inr htu)
            · exact (lowcenter_clash G hg hD hdD heD hrD hde (Ne.symm hrd) (Ne.symm hre) hda
                hex hez hzx.symm hax hru₁ hu hau₁ htu).elim
            · exact Or.inr htu
          · by_cases hB : ∃ u₁, G.Adj s u₁ ∧ G.Adj b u₁
            · obtain ⟨u₁, hru₁, hbu₁⟩ := hB
              refine lowcenter_deg_le_two G (fun u => G.Adj a u ∨ G.Adj b u)
                (fun u => G.Adj z u) ?_ uab uz
              intro u hu
              obtain ⟨t, ht, htu⟩ := hno u hu
              rcases ht with h | h | h | h <;> subst h
              · exact Or.inl (Or.inl htu)
              · exact Or.inl (Or.inr htu)
              · exact Or.inr htu
              · exact (lowcenter_clash G hg hD hdD hfD hrD hdf (Ne.symm hrd) (Ne.symm hrf) hdb
                  hfy hfw hwy.symm hby hru₁ hu hbu₁ htu).elim
            · refine lowcenter_deg_le_two G (fun u => G.Adj z u) (fun u => G.Adj w u) ?_ uz uw
              intro u hu
              obtain ⟨t, ht, htu⟩ := hno u hu
              rcases ht with h | h | h | h <;> subst h
              · exact (hA ⟨u, hu, htu⟩).elim
              · exact (hB ⟨u, hu, htu⟩).elim
              · exact Or.inl htu
              · exact Or.inr htu
        have := h3 s hrD
        omega
      obtain ⟨u, hru, hnu⟩ := hret
      apply hpriv s u hs hru
      · intro huS
        rcases (hmemS u).mp huS with ⟨huD, -⟩ | hT
        · exact lowcenter_ne_center G hD hrD hru huD rfl
        · rcases hTcen u hT s hrD hru with h | h | h
          · exact hrd h
          · exact hre h
          · exact hrf h
      · intro t ht htu
        rcases (hmemS t).mp ht with ⟨htD, -⟩ | hT
        · exact lowcenter_center_eq G hD htD hrD htu hru
        · exact (hnu t hT htu).elim
    · rcases hT with h | h | h | h <;> subst h
      · -- `a` with private edge `a x`
        apply hpriv _ x haS hax
        · intro hxS
          rcases (hmemS x).mp hxS with ⟨hxD', -⟩ | hT
          · exact hxD hxD'
          · rcases hT with h | h | h | h
            · exact hax.ne h.symm
            · exact lowcenter_bne G hD hdD heD hde hdb hex h.symm
            · exact hzx h.symm
            · exact lowcenter_bne G hD heD hfD hef hex hfw h
        · intro t ht htx
          rcases (hmemS t).mp ht with ⟨htD, -, hte, -⟩ | hT
          · exact absurd (lowcenter_center_eq G hD htD heD htx hex) hte
          · rcases hT with h | h | h | h <;> subst h
            · rfl
            · exact absurd (lowcenter_unique_edge G hg hD hdD heD hde hdb hda hex hex htx hax).1
                hab.symm
            · exact (no_triangle G hg hez htx hex.symm).elim
            · exact (hxCf _ hfw htx.symm).elim
      · -- `b` with private edge `b y`
        apply hpriv _ y hbS hby
        · intro hyS
          rcases (hmemS y).mp hyS with ⟨hyD', -⟩ | hT
          · exact hyD hyD'
          · rcases hT with h | h | h | h
            · exact lowcenter_bne G hD hdD hfD hdf hda hfy h.symm
            · exact hby.ne h.symm
            · exact lowcenter_bne G hD hfD heD hef.symm hfy hez h
            · exact hwy h.symm
        · intro t ht hty
          rcases (hmemS t).mp ht with ⟨htD, -, -, htf⟩ | hT
          · exact absurd (lowcenter_center_eq G hD htD hfD hty hfy) htf
          · rcases hT with h | h | h | h <;> subst h
            · exact absurd (lowcenter_unique_edge G hg hD hdD hfD hdf hda hdb hfy hfy hty hby).1
                hab
            · rfl
            · exact (hyCe _ hez hty.symm).elim
            · exact (no_triangle G hg hfw hty hfy.symm).elim
      · -- `z` with private edge `z e`
        apply hpriv _ e hzS hez.symm (hcS e heD (Or.inr (Or.inl rfl)))
        intro t ht hte
        rcases (hmemS t).mp ht with ⟨htD, -, hte', -⟩ | hT
        · exact (efficient_independent G hD htD heD hte' hte).elim
        · rcases hT with h | h | h | h <;> subst h
          · exact absurd (lowcenter_center_eq G hD heD hdD hte.symm hda) (Ne.symm hde)
          · exact absurd (lowcenter_center_eq G hD heD hdD hte.symm hdb) (Ne.symm hde)
          · rfl
          · exact absurd (lowcenter_center_eq G hD heD hfD hte.symm hfw) hef
      · -- `w` with private edge `w f`
        apply hpriv _ f hwS hfw.symm (hcS f hfD (Or.inr (Or.inr rfl)))
        intro t ht htf
        rcases (hmemS t).mp ht with ⟨htD, -, -, htf'⟩ | hT
        · exact (efficient_independent G hD htD hfD htf' htf).elim
        · rcases hT with h | h | h | h <;> subst h
          · exact absurd (lowcenter_center_eq G hD hfD hdD htf.symm hda) (Ne.symm hdf)
          · exact absurd (lowcenter_center_eq G hD hfD hdD htf.symm hdb) (Ne.symm hdf)
          · exact absurd (lowcenter_center_eq G hD hfD heD htf.symm hez) (Ne.symm hef)
          · rfl
  -- counting
  have hbase := efficient_minimal G (fun v => by have := hdeg v; omega) hD
  have heq := hw S D hmin hbase
  have hsub : ({d, e, f} : Set V) ⊆ D := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with h | h | h <;> subst h <;> assumption
  have h3c : ({d, e, f} : Set V).ncard = 3 := Set.ncard_eq_three.mpr ⟨d, e, f, hde, hdf, hef, rfl⟩
  have hRc := Set.ncard_sdiff_add_ncard_of_subset hsub
  have hTc : ({a, b, z, w} : Set V).ncard = 4 := by
    have h1 : ({z, w} : Set V).ncard = 2 := Set.ncard_pair hzw'
    have h2 : ({b, z, w} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hbz, hbw]), h1]
    rw [Set.ncard_insert_of_notMem (by simp [hab, haz, haw]), h2]
  have hdisj : Disjoint (D \ {d, e, f}) ({a, b, z, w} : Set V) := by
    rw [Set.disjoint_left]
    intro t htR htT
    exact hTD t (by simpa using htT) htR.1
  have hSc := Set.ncard_union_eq hdisj
  rw [← hS] at hSc
  omega

lemma layer_no_quadrilateral (G : SimpleGraph V) (hg : 8 ≤ G.girth) {a b c d : V}
    (hn : [b, c, d, a].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hda : G.Adj d a) : False := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      simpa [w] using hn
    · simp [w]
  have := G.girth_le_length hw
  simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

lemma layer_adj_dist (G : SimpleGraph V) {r a b : V} (h : G.Adj a b) :
    G.dist r b ≤ G.dist r a + 1 ∧ G.dist r a ≤ G.dist r b + 1 := by
  rcases h.diff_dist_adj (u := r) with h1 | h1 | h1 <;> omega

lemma layer_parent (G : SimpleGraph V) (hconn : G.Connected) {r x : V} {k : ℕ}
    (h : G.dist r x = k + 1) : ∃ y, G.Adj y x ∧ G.dist r y = k := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x r
  rw [SimpleGraph.dist_comm, h] at hp
  cases p with
  | nil => simp at hp
  | cons hxy q =>
    refine ⟨_, hxy.symm, ?_⟩
    have h1 := SimpleGraph.dist_le q
    simp only [SimpleGraph.Walk.length_cons] at hp
    have h2 := layer_adj_dist G (r := r) hxy
    rw [SimpleGraph.dist_comm] at h1
    omega

/-- Appendix: no independent subset of layer four dominates layer three. -/
lemma layer_obstruction [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hw : WellVeCovered G)
    (hdeg : ∀ v, 2 ≤ G.degree v) (hg : 8 ≤ G.girth) (r : V) :
    ¬ ∃ P : Set V, P ⊆ Layer G r 4 ∧ G.IsIndepSet P ∧
      ∀ x ∈ Layer G r 3, ∃ p ∈ P, G.Adj x p := by
  rintro ⟨P, hPL, hPi, hPdom⟩
  have hadjd : ∀ {a b : V}, G.Adj a b →
      G.dist r b ≤ G.dist r a + 1 ∧ G.dist r a ≤ G.dist r b + 1 :=
    fun h => layer_adj_dist G h
  have hd0 : ∀ {x : V}, G.dist r x = 0 ↔ r = x := hconn.dist_eq_zero_iff
  have hd1 : ∀ {x : V}, G.dist r x = 1 ↔ G.Adj r x := SimpleGraph.dist_eq_one_iff_adj
  have hne : ∀ {x y : V}, G.dist r x ≠ G.dist r y → x ≠ y := fun h e => h (e ▸ rfl)
  have hr0 : G.dist r r = 0 := SimpleGraph.dist_self
  -- a maximal independent set of `G - B₃` containing `P`
  obtain ⟨A, hA⟩ := exists_maximal_of_wellFoundedGT
    (fun S : Set V => P ⊆ S ∧ S ⊆ {x | 4 ≤ G.dist r x} ∧ G.IsIndepSet S)
    ⟨P, subset_rfl, fun x hx => by
      have : G.dist r x = 4 := hPL hx
      show 4 ≤ G.dist r x
      omega, hPi⟩
  have hAdom : ∀ y, 4 ≤ G.dist r y → y ∈ A ∨ ∃ a ∈ A, G.Adj a y := by
    intro y hy
    by_contra hn
    push Not at hn
    obtain ⟨hyA, hna⟩ := hn
    have hi : G.IsIndepSet (insert y A) := by
      intro a ha b hb hab
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact False.elim (hab rfl)
      · exact fun h => hna b hb h.symm
      · exact hna a ha
      · exact hA.prop.2.2 ha hb hab
    have hP : P ⊆ insert y A ∧ insert y A ⊆ {x | 4 ≤ G.dist r x} ∧
        G.IsIndepSet (insert y A) :=
      ⟨hA.prop.1.trans (Set.subset_insert _ _), Set.insert_subset hy hA.prop.2.1, hi⟩
    exact hyA (hA.2 hP (Set.subset_insert y A) (Set.mem_insert y A))
  -- `{r} ∪ A` is ve-dominating
  have hrA : IsVeDominating G (insert r A) := by
    intro a b hab
    have hab' := hadjd hab
    by_cases ha1 : G.dist r a ≤ 1
    · refine ⟨r, Set.mem_insert _ _, ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha1 with h | h
      · exact Or.inl (hd0.mp h)
      · exact Or.inr (Or.inr (Or.inl (hd1.mp h)))
    by_cases hb1 : G.dist r b ≤ 1
    · refine ⟨r, Set.mem_insert _ _, ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb1 with h | h
      · exact Or.inr (Or.inl (hd0.mp h))
      · exact Or.inr (Or.inr (Or.inr (hd1.mp h)))
    by_cases ha4 : 4 ≤ G.dist r a
    · rcases hAdom a ha4 with h | ⟨w, hw, hwa⟩
      · exact ⟨a, Or.inr h, Or.inl rfl⟩
      · exact ⟨w, Or.inr hw, Or.inr (Or.inr (Or.inl hwa))⟩
    by_cases hb4 : 4 ≤ G.dist r b
    · rcases hAdom b hb4 with h | ⟨w, hw, hwb⟩
      · exact ⟨b, Or.inr h, Or.inr (Or.inl rfl)⟩
      · exact ⟨w, Or.inr hw, Or.inr (Or.inr (Or.inr hwb))⟩
    by_cases ha3 : G.dist r a = 3
    · obtain ⟨p, hp, hap⟩ := hPdom a ha3
      exact ⟨p, Or.inr (hA.prop.1 hp), Or.inr (Or.inr (Or.inl hap.symm))⟩
    by_cases hb3 : G.dist r b = 3
    · obtain ⟨p, hp, hbp⟩ := hPdom b hb3
      exact ⟨p, Or.inr (hA.prop.1 hp), Or.inr (Or.inr (Or.inr hbp.symm))⟩
    exfalso
    have ha2 : G.dist r a = 1 + 1 := by omega
    have hb2 : G.dist r b = 1 + 1 := by omega
    obtain ⟨a1, ha1a, ha1d⟩ := layer_parent G hconn ha2
    obtain ⟨b1, hb1b, hb1d⟩ := layer_parent G hconn hb2
    have hra1 := hd1.mp ha1d
    have hrb1 := hd1.mp hb1d
    by_cases h : a1 = b1
    · subst h
      exact no_triangle G hg ha1a hab hb1b.symm
    · have n1 : a1 ≠ a := hne (by omega)
      have n2 : a1 ≠ b := hne (by omega)
      have n3 : a1 ≠ r := hne (by omega)
      have n4 : a ≠ b1 := hne (by omega)
      have n5 : a ≠ r := hne (by omega)
      have n6 : b ≠ b1 := hne (by omega)
      have n7 : b ≠ r := hne (by omega)
      have n8 : b1 ≠ r := hne (by omega)
      have hnodup : [a1, a, b, b1, r].Nodup := by
        simp [n1, n2, n3, n4, n5, n6, n7, n8, h, hab.ne]
      exact no_pentagon G hg hnodup hra1 ha1a hab hb1b.symm hrb1.symm
  -- a minimal `A' ⊆ A` keeping `{r} ∪ A'` ve-dominating
  obtain ⟨A', hA'⟩ := exists_minimalFor_of_wellFoundedLT
    (fun S : Set V => S ⊆ A ∧ IsVeDominating G (insert r S)) Set.ncard ⟨A, subset_rfl, hrA⟩
  have hA'A : A' ⊆ A := hA'.prop.1
  have hA'dom : IsVeDominating G (insert r A') := hA'.prop.2
  have hA'far : ∀ q ∈ A', 4 ≤ G.dist r q := fun q hq => hA.prop.2.1 (hA'A hq)
  have hA'i : G.IsIndepSet A' := hA.prop.2.2.mono hA'A
  have hpriv : ∀ q ∈ A', ∃ a b, G.Adj a b ∧ VeDominates G q a b ∧
      ¬ VeDominates G r a b ∧ ∀ w ∈ A', VeDominates G w a b → w = q := by
    intro q hq
    have hn : ¬ IsVeDominating G (insert r (A' \ {q})) := by
      intro h
      exact hA'.not_lt ⟨Set.sdiff_subset.trans hA'A, h⟩ (Set.ncard_sdiff_singleton_lt_of_mem hq)
    simp only [IsVeDominating, not_forall, not_exists, not_and] at hn
    obtain ⟨a, b, hab, hn⟩ := hn
    obtain ⟨w, hw, hwab⟩ := hA'dom a b hab
    have hwq : w = q := by
      rcases hw with hw | hw
      · exact False.elim (hn w (by rw [hw]; exact Set.mem_insert r _) hwab)
      · by_contra hne'
        exact hn w (Or.inr ⟨hw, hne'⟩) hwab
    subst hwq
    refine ⟨a, b, hab, hwab, fun h => hn r (Set.mem_insert r _) h, ?_⟩
    intro u hu hua
    by_contra hne'
    exact hn u (Or.inr ⟨hu, hne'⟩) hua
  -- the set `T = N(r) ∪ A'`
  have hTi : G.IsIndepSet (G.neighborSet r ∪ A') := by
    intro x hx y hy hxy hadj
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact no_triangle G hg hx hadj hy.symm
    · have h1 := hadjd hadj
      have h2 := hA'far y hy
      have h3 := hd1.mpr hx
      omega
    · have h1 := hadjd hadj
      have h2 := hA'far x hx
      have h3 := hd1.mpr hy
      omega
    · exact hA'i hx hy hxy hadj
  have hTd : IsVeDominating G (G.neighborSet r ∪ A') := by
    intro a b hab
    obtain ⟨w, hw, hwab⟩ := hA'dom a b hab
    rcases hw with hw | hw
    · rw [hw] at hwab
      rcases hwab with h | h | h | h
      · exact ⟨b, Set.mem_union_left _ (show G.Adj r b from h ▸ hab), Or.inr (Or.inl rfl)⟩
      · exact ⟨a, Set.mem_union_left _ (show G.Adj r a from h ▸ hab.symm), Or.inl rfl⟩
      · exact ⟨a, Set.mem_union_left _ h, Or.inl rfl⟩
      · exact ⟨b, Set.mem_union_left _ h, Or.inr (Or.inl rfl)⟩
    · exact ⟨w, Set.mem_union_right _ hw, hwab⟩
  have hTp : ∀ v ∈ G.neighborSet r ∪ A', ∃ a b, IsPrivateEdge G (G.neighborSet r ∪ A') v a b := by
    intro v hv
    rcases hv with hv | hv
    · have hrv : G.Adj r v := hv
      have hv1 : G.dist r v = 1 := hd1.mpr hrv
      obtain ⟨z, hvz, hzr⟩ : ∃ z, G.Adj v z ∧ z ≠ r := by
        by_contra hcon
        push Not at hcon
        have hsub : G.neighborFinset v ⊆ {r} := fun z hz =>
          Finset.mem_singleton.mpr (hcon z ((G.mem_neighborFinset v z).mp hz))
        have h1 := Finset.card_le_card hsub
        rw [G.card_neighborFinset_eq_degree, Finset.card_singleton] at h1
        have := hdeg v
        omega
      have hz2 : G.dist r z = 2 := by
        have h1 := hadjd hvz
        have h0 : G.dist r z ≠ 0 := fun h => hzr (hd0.mp h).symm
        have h1' : G.dist r z ≠ 1 := fun h => no_triangle G hg hrv hvz (hd1.mp h).symm
        omega
      refine ⟨v, z, hvz, Or.inl rfl, ?_⟩
      intro w hw hwvz
      rcases hw with hw | hw
      · have hrw : G.Adj r w := hw
        have hw1 : G.dist r w = 1 := hd1.mpr hrw
        by_contra hwv
        rcases hwvz with h | h | h | h
        · exact hwv h
        · rw [h] at hw1; omega
        · exact no_triangle G hg hrw h hrv.symm
        · have n1 : v ≠ z := hvz.ne
          have n2 : v ≠ r := hne (by omega)
          have n3 : z ≠ w := hne (by omega)
          have n4 : z ≠ r := hzr
          have n5 : w ≠ r := hne (by omega)
          have hnodup : [v, z, w, r].Nodup := by
            simp [n1, n2, n3, n4, n5, Ne.symm hwv]
          exact layer_no_quadrilateral G hg hnodup hrv hvz h.symm hrw.symm
      · have h4 := hA'far w hw
        exfalso
        rcases hwvz with h | h | h | h
        · rw [h] at h4; omega
        · rw [h] at h4; omega
        · have := hadjd h; omega
        · have := hadjd h; omega
    · obtain ⟨a, b, hab, hqab, hrab, hpab⟩ := hpriv v hv
      have hvd := hA'far v hv
      have hab' := hadjd hab
      have ha2 : 2 ≤ G.dist r a := by
        have h0 : G.dist r a ≠ 0 := fun h => hrab (Or.inl (hd0.mp h))
        have h1 : G.dist r a ≠ 1 := fun h => hrab (Or.inr (Or.inr (Or.inl (hd1.mp h))))
        omega
      have hb2 : 2 ≤ G.dist r b := by
        have h0 : G.dist r b ≠ 0 := fun h => hrab (Or.inr (Or.inl (hd0.mp h)))
        have h1 : G.dist r b ≠ 1 := fun h => hrab (Or.inr (Or.inr (Or.inr (hd1.mp h))))
        omega
      by_cases hs : ∃ s, G.Adj r s ∧ VeDominates G s a b
      · obtain ⟨s, hrs, hsab⟩ := hs
        have hs1 : G.dist r s = 1 := hd1.mpr hrs
        obtain ⟨x, hvx, hx3, hxpriv⟩ : ∃ x, G.Adj v x ∧ G.dist r x = 3 ∧
            ∀ w ∈ A', (w = x ∨ G.Adj w x) → w = v := by
          rcases hsab with h | h | h | h
          · rw [← h] at ha2; omega
          · rw [← h] at hb2; omega
          · -- `a` is in layer two
            have hsa := hadjd h
            rcases hqab with h' | h' | h' | h'
            · rw [h'] at hvd; omega
            · rw [h'] at hvd; omega
            · have := hadjd h'; omega
            · refine ⟨b, h', ?_, ?_⟩
              · have := hadjd h'; omega
              · intro w hw hwx
                apply hpab w hw
                rcases hwx with e | e
                · exact Or.inr (Or.inl e)
                · exact Or.inr (Or.inr (Or.inr e))
          · -- `b` is in layer two
            have hsb := hadjd h
            rcases hqab with h' | h' | h' | h'
            · rw [h'] at hvd; omega
            · rw [h'] at hvd; omega
            · refine ⟨a, h', ?_, ?_⟩
              · have := hadjd h'; omega
              · intro w hw hwx
                apply hpab w hw
                rcases hwx with e | e
                · exact Or.inl e
                · exact Or.inr (Or.inr (Or.inl e))
            · have := hadjd h'; omega
        refine ⟨v, x, hvx, Or.inl rfl, ?_⟩
        intro w hw hwvx
        rcases hw with hw | hw
        · have hrw : G.Adj r w := hw
          have hw1 : G.dist r w = 1 := hd1.mpr hrw
          exfalso
          rcases hwvx with h | h | h | h
          · rw [h] at hw1; omega
          · rw [h] at hw1; omega
          · have := hadjd h; omega
          · have := hadjd h; omega
        · rcases hwvx with h | h | h | h
          · exact h
          · exact hxpriv w hw (Or.inl h)
          · exact False.elim (hA'i hw hv h.ne h)
          · exact hxpriv w hw (Or.inr h)
      · push Not at hs
        refine ⟨a, b, hab, hqab, ?_⟩
        intro w hw hwab
        rcases hw with hw | hw
        · exact absurd hwab (hs w hw)
        · exact hpab w hw hwab
  have hT : IsMinIndepVeDominating G (G.neighborSet r ∪ A') :=
    (minimal_iff_private_edges G _).mpr ⟨hTi, hTd, hTp⟩
  have hrA'i : G.IsIndepSet (insert r A') := by
    intro x hx y hy hxy hadj
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hxy (hx.trans hy.symm)
    · rw [hx] at hadj
      have h1 := hadjd hadj
      have h2 := hA'far y hy
      omega
    · rw [hy] at hadj
      have h1 := hadjd hadj
      have h2 := hA'far x hx
      omega
    · exact hA'i hx hy hxy hadj
  have hle := common_size_le G hw hT hrA'i hA'dom
  have h1 := Set.ncard_insert_le r A'
  have hdisj : Disjoint (G.neighborSet r) A' := Set.disjoint_left.mpr fun x hx hxA => by
    have h1 := hA'far x hxA
    have h2 := hd1.mpr hx
    omega
  have h2 := Set.ncard_union_eq hdisj
  have h3 : (G.neighborSet r).ncard = G.degree r := by
    nth_rewrite 1 [← G.coe_neighborFinset]
    rw [Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]
  have := hdeg r
  omega

open scoped Classical in
/-- Equation (1): compare the two partitions into closed neighborhoods. -/
lemma degree_exchange_identity [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D E : Set V} (hD : IsEfficientDominating G D)
    (hE : IsEfficientDominating G E) (hc : D.ncard = E.ncard) :
    ∑ v ∈ (D \ E).toFinset, G.degree v = ∑ v ∈ (E \ D).toFinset, G.degree v := by
  classical
  have hsumD := efficient_partition_card G hD
  have hsumE := efficient_partition_card G hE
  have hsum : ∑ v ∈ D.toFinset, G.degree v = ∑ v ∈ E.toFinset, G.degree v := by
    omega
  have hsplitD := Finset.sum_sdiff (f := fun v => G.degree v)
    (Finset.inter_subset_left : D.toFinset ∩ E.toFinset ⊆ D.toFinset)
  have hsplitE := Finset.sum_sdiff (f := fun v => G.degree v)
    (Finset.inter_subset_right : D.toFinset ∩ E.toFinset ⊆ E.toFinset)
  have hdiffD : D.toFinset \ (D.toFinset ∩ E.toFinset) = (D \ E).toFinset := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter, Set.mem_toFinset, Set.mem_sdiff]
    tauto
  have hdiffE : E.toFinset \ (D.toFinset ∩ E.toFinset) = (E \ D).toFinset := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter, Set.mem_toFinset, Set.mem_sdiff]
    tauto
  rw [hdiffD] at hsplitD
  rw [hdiffE] at hsplitE
  omega

/-! Helpers for `step1_exchange_geometry` (prefix `step1_`). -/

lemma step1_no_quad (G : SimpleGraph V) (hg : 8 ≤ G.girth) {a b c d : V}
    (hn : [b, c, d, a].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hda : G.Adj d a) : False := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      simpa [w] using hn
    · simp [w]
  have := G.girth_le_length hw
  simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

lemma step1_no_hex (G : SimpleGraph V) (hg : 8 ≤ G.girth) {a b c d e f : V}
    (hn : [b, c, d, e, f, a].Nodup)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfa : G.Adj f a) : False := by
  let w : G.Walk a a :=
    .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfa .nil)))))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      simpa [w] using hn
    · simp [w]
  have := G.girth_le_length hw
  simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

lemma step1_no_hept (G : SimpleGraph V) (hg : 8 ≤ G.girth) {a b c d e f k : V}
    (hn : [b, c, d, e, f, k, a].Nodup)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfk : G.Adj f k) (hka : G.Adj k a) : False := by
  let w : G.Walk a a :=
    .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfk (.cons hka .nil))))))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      simpa [w] using hn
    · simp [w]
  have := G.girth_le_length hw
  simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

lemma step1_adjs (G : SimpleGraph V) {D : Set V} {c : Fin 9 → V}
    (hc : IsAlignedNineCycle G D c) :
    G.Adj (c 0) (c 1) ∧ G.Adj (c 1) (c 2) ∧ G.Adj (c 2) (c 3) ∧ G.Adj (c 3) (c 4) ∧
    G.Adj (c 4) (c 5) ∧ G.Adj (c 5) (c 6) ∧ G.Adj (c 6) (c 7) ∧ G.Adj (c 7) (c 8) ∧
    G.Adj (c 8) (c 0) :=
  ⟨hc.2.1 0, hc.2.1 1, hc.2.1 2, hc.2.1 3, hc.2.1 4, hc.2.1 5, hc.2.1 6, hc.2.1 7,
    hc.2.1 8⟩

lemma step1_blk (G : SimpleGraph V) {D : Set V} (hD : IsEfficientDominating G D)
    {a b x y : V} (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b)
    (hax : ClosedAdjacent G a x) (hby : ClosedAdjacent G b y) : x ≠ y := by
  rintro rfl
  exact hab ((hD x).unique ⟨ha, hax⟩ ⟨hb, hby⟩)

lemma step1_inblk_cyc (G : SimpleGraph V) {D : Set V} {c : Fin 9 → V}
    (hc : IsAlignedNineCycle G D c) (i : Fin 9) :
    ClosedAdjacent G (c 0) (c i) ∨ ClosedAdjacent G (c 3) (c i) ∨
      ClosedAdjacent G (c 6) (c i) := by
  obtain ⟨h01, h12, h23, h34, h45, h56, h67, h78, h80⟩ := step1_adjs G hc
  fin_cases i
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr h01)
  · exact Or.inr (Or.inl (Or.inr h23.symm))
  · exact Or.inr (Or.inl (Or.inl rfl))
  · exact Or.inr (Or.inl (Or.inr h34))
  · exact Or.inr (Or.inr (Or.inr h56.symm))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr h67))
  · exact Or.inl (Or.inr h80.symm)

lemma step1_T_inblk (G : SimpleGraph V) {D : Set V} {c : Fin 9 → V}
    (hc : IsAlignedNineCycle G D c) {t : V} (ht : G.Adj (c 6) t) {y : V}
    (hy : y ∈ ExchangeInserted c t) :
    ClosedAdjacent G (c 0) y ∨ ClosedAdjacent G (c 3) y ∨ ClosedAdjacent G (c 6) y := by
  obtain ⟨h01, h12, h23, h34, h45, h56, h67, h78, h80⟩ := step1_adjs G hc
  simp only [ExchangeInserted, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inr h01)
  · exact Or.inl (Or.inr h80.symm)
  · exact Or.inr (Or.inl (Or.inr h34))
  · exact Or.inr (Or.inr (Or.inr ht))

lemma step1_ret_far (G : SimpleGraph V) {D : Set V} (hD : IsEfficientDominating G D)
    {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c) {w a : V}
    (hw : w ∈ ExchangeRetained D c)
    (ha : ClosedAdjacent G (c 0) a ∨ ClosedAdjacent G (c 3) a ∨ ClosedAdjacent G (c 6) a)
    (hwa : ClosedAdjacent G w a) : False := by
  have hw1 : w ∈ D := hw.1
  have hw2 : w ∉ ({c 0, c 3, c 6} : Set V) := hw.2
  rcases ha with ha | ha | ha
  · exact hw2 (by rw [(hD a).unique ⟨hw1, hwa⟩ ⟨hc.2.2.1, ha⟩]; simp)
  · exact hw2 (by rw [(hD a).unique ⟨hw1, hwa⟩ ⟨hc.2.2.2.1, ha⟩]; simp)
  · exact hw2 (by rw [(hD a).unique ⟨hw1, hwa⟩ ⟨hc.2.2.2.2, ha⟩]; simp)

lemma step1_T_not_ret (G : SimpleGraph V) {D : Set V} (hD : IsEfficientDominating G D)
    {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c) {t : V} (ht : G.Adj (c 6) t) {y : V}
    (hy : y ∈ ExchangeInserted c t) : y ∉ ExchangeRetained D c := fun hr =>
  step1_ret_far G hD hc hr (step1_T_inblk G hc ht hy) (Or.inl rfl)

lemma step1_ret_nodom (G : SimpleGraph V) {D : Set V} (hD : IsEfficientDominating G D)
    {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c) {w a b : V}
    (hw : w ∈ ExchangeRetained D c)
    (ha : ClosedAdjacent G (c 0) a ∨ ClosedAdjacent G (c 3) a ∨ ClosedAdjacent G (c 6) a)
    (hb : ClosedAdjacent G (c 0) b ∨ ClosedAdjacent G (c 3) b ∨ ClosedAdjacent G (c 6) b)
    (hv : VeDominates G w a b) : False := by
  rcases hv with h | h | h | h
  · exact step1_ret_far G hD hc hw ha (Or.inl h)
  · exact step1_ret_far G hD hc hw hb (Or.inl h)
  · exact step1_ret_far G hD hc hw ha (Or.inr h)
  · exact step1_ret_far G hD hc hw hb (Or.inr h)

lemma step1_ret_ne (G : SimpleGraph V) {D : Set V} (hD : IsEfficientDominating G D)
    {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c) {t : V} (ht : G.Adj (c 6) t)
    {h x : V} (hh : h ∈ ExchangeRetained D c) (hx : ClosedAdjacent G h x) :
    (∀ i, x ≠ c i) ∧ (∀ i, c i ≠ x) ∧ x ≠ t ∧ t ≠ x := by
  have h1 : ∀ i, x ≠ c i := by
    rintro i rfl
    exact step1_ret_far G hD hc hh (step1_inblk_cyc G hc i) hx
  have h2 : x ≠ t := by
    rintro rfl
    exact step1_ret_far G hD hc hh (Or.inr (Or.inr (Or.inr ht))) hx
  exact ⟨h1, fun i e => h1 i e.symm, h2, fun e => h2 e.symm⟩

lemma step1_t_ne (G : SimpleGraph V) {D : Set V} (hD : IsEfficientDominating G D)
    {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c) {t : V}
    (ht : G.Adj (c 6) t) (ht5 : t ≠ c 5) (ht7 : t ≠ c 7) :
    (∀ i, t ≠ c i) ∧ (∀ i, c i ≠ t) := by
  have h0 (x : V) (hx : ClosedAdjacent G (c 0) x) : t ≠ x :=
    step1_blk G hD hc.2.2.2.2 hc.2.2.1 (hc.1.ne (by decide)) (Or.inr ht) hx
  have h3 (x : V) (hx : ClosedAdjacent G (c 3) x) : t ≠ x :=
    step1_blk G hD hc.2.2.2.2 hc.2.2.2.1 (hc.1.ne (by decide)) (Or.inr ht) hx
  have key : ∀ i, t ≠ c i := by
    intro i
    fin_cases i
    · exact h0 _ (Or.inl rfl)
    · exact h0 _ (Or.inr (hc.2.1 0))
    · exact h3 _ (Or.inr (hc.2.1 2).symm)
    · exact h3 _ (Or.inl rfl)
    · exact h3 _ (Or.inr (hc.2.1 3))
    · exact ht5
    · exact ht.ne.symm
    · exact ht7
    · exact h0 _ (Or.inr (hc.2.1 8).symm)
  exact ⟨key, fun i e => key i e.symm⟩

lemma step1_chords (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V} {c : Fin 9 → V}
    (hc : IsAlignedNineCycle G D c) :
    ¬ G.Adj (c 1) (c 8) ∧ ¬ G.Adj (c 1) (c 4) ∧ ¬ G.Adj (c 8) (c 4) ∧
    ¬ G.Adj (c 8) (c 2) ∧ ¬ G.Adj (c 4) (c 2) ∧ ¬ G.Adj (c 1) (c 7) ∧
    ¬ G.Adj (c 4) (c 7) ∧ ¬ G.Adj (c 1) (c 3) ∧ ¬ G.Adj (c 8) (c 3) := by
  obtain ⟨h01, h12, h23, h34, h45, h56, h67, h78, h80⟩ := step1_adjs G hc
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact no_triangle G hg h80 h01 h
  · exact step1_no_quad G hg (by simp [hc.1.eq_iff]) h12 h23 h34 h.symm
  · exact no_pentagon G hg (by simp [hc.1.eq_iff]) h45 h56 h67 h78 h
  · exact step1_no_quad G hg (by simp [hc.1.eq_iff]) h80 h01 h12 h.symm
  · exact no_triangle G hg h23 h34 h
  · exact step1_no_quad G hg (by simp [hc.1.eq_iff]) h01.symm h80.symm h78.symm h.symm
  · exact step1_no_quad G hg (by simp [hc.1.eq_iff]) h45 h56 h67 h.symm
  · exact no_triangle G hg h12 h23 h.symm
  · exact no_pentagon G hg (by simp [hc.1.eq_iff]) h80 h01 h12 h23 h.symm

lemma step1_tchords (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {t : V} (ht : G.Adj (c 6) t) (htq : t ≠ c 5) (hty : t ≠ c 7) :
    ¬ G.Adj t (c 1) ∧ ¬ G.Adj t (c 2) ∧ ¬ G.Adj t (c 8) ∧ ¬ G.Adj t (c 7) ∧
    ¬ G.Adj t (c 4) ∧ ¬ G.Adj t (c 3) := by
  obtain ⟨htn, htn'⟩ := step1_t_ne G hD hc ht htq hty
  obtain ⟨h01, h12, h23, h34, h45, h56, h67, h78, h80⟩ := step1_adjs G hc
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact step1_no_hex G hg (by simp [hc.1.eq_iff, htn, htn']) h01 h.symm ht.symm h67 h78 h80
  · exact step1_no_hex G hg (by simp [hc.1.eq_iff, htn, htn'])
      h.symm ht.symm h56.symm h45.symm h34.symm h23.symm
  · exact step1_no_quad G hg (by simp [hc.1.eq_iff, htn, htn']) ht.symm h67 h78 h.symm
  · exact no_triangle G hg ht.symm h67 h.symm
  · exact step1_no_quad G hg (by simp [hc.1.eq_iff, htn, htn']) h45 h56 ht h
  · exact hc.1.ne (show (3 : Fin 9) ≠ 6 by decide)
      ((hD t).unique ⟨hc.2.2.2.1, Or.inr h.symm⟩ ⟨hc.2.2.2.2, Or.inr ht⟩)

lemma step1_indep (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {t : V} (ht : G.Adj (c 6) t) (htq : t ≠ c 5) (hty : t ≠ c 7) :
    G.IsIndepSet (ExchangeRetained D c ∪ ExchangeInserted c t) := by
  have hiD := efficient_independent G hD
  obtain ⟨n18, n14, n84, -, -, -, -, -, -⟩ := step1_chords G hg hc
  obtain ⟨t1, -, t8, -, t4, -⟩ := step1_tchords G hg hD hc ht htq hty
  intro x hx y hy hxy hadj
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hiD hx.1 hy.1 hxy hadj
  · exact step1_ret_far G hD hc hx (step1_T_inblk G hc ht hy) (Or.inr hadj)
  · exact step1_ret_far G hD hc hy (step1_T_inblk G hc ht hx) (Or.inr hadj.symm)
  · simp only [ExchangeInserted, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first
      | exact hxy rfl
      | exact n18 hadj | exact n18 hadj.symm | exact n14 hadj | exact n14 hadj.symm
      | exact n84 hadj | exact n84 hadj.symm | exact t1 hadj | exact t1 hadj.symm
      | exact t8 hadj | exact t8 hadj.symm | exact t4 hadj | exact t4 hadj.symm

lemma step1_p03 (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {u v : V} (hu : G.Adj (c 0) u) (hv : G.Adj (c 3) v) (huv : G.Adj u v) :
    u = c 1 ∨ v = c 2 := by
  by_contra hn
  push_neg at hn
  obtain ⟨h01, h12, h23, h34, h45, h56, h67, h78, h80⟩ := step1_adjs G hc
  have hb (x y : V) (hx : ClosedAdjacent G (c 0) x) (hy : ClosedAdjacent G (c 3) y) : x ≠ y :=
    step1_blk G hD hc.2.2.1 hc.2.2.2.1 (hc.1.ne (by decide)) hx hy
  have hu2 := hb u (c 2) (Or.inr hu) (Or.inr h23.symm)
  have hu3 := hb u (c 3) (Or.inr hu) (Or.inl rfl)
  have hv0 := hb (c 0) v (Or.inl rfl) (Or.inr hv)
  have hv1 := hb (c 1) v (Or.inr h01) (Or.inr hv)
  exact step1_no_hex G hg (by simp [hc.1.eq_iff, hn.1, hn.2, hn.1.symm, hn.2.symm, hu2, hu3,
      hv0, hv1, hu2.symm, hu3.symm, hv0.symm, hv1.symm, hu.ne, hu.ne.symm, hv.ne, hv.ne.symm,
      huv.ne, huv.ne.symm]) h01 h12 h23 hv huv.symm hu.symm

lemma step1_p06 (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {u v : V} (hu : G.Adj (c 0) u) (hv : G.Adj (c 6) v) (huv : G.Adj u v) :
    u = c 8 ∨ v = c 7 := by
  by_contra hn
  push_neg at hn
  obtain ⟨h01, h12, h23, h34, h45, h56, h67, h78, h80⟩ := step1_adjs G hc
  have hb (x y : V) (hx : ClosedAdjacent G (c 0) x) (hy : ClosedAdjacent G (c 6) y) : x ≠ y :=
    step1_blk G hD hc.2.2.1 hc.2.2.2.2 (hc.1.ne (by decide)) hx hy
  have hu7 := hb u (c 7) (Or.inr hu) (Or.inr h67)
  have hu6 := hb u (c 6) (Or.inr hu) (Or.inl rfl)
  have hv0 := hb (c 0) v (Or.inl rfl) (Or.inr hv)
  have hv8 := hb (c 8) v (Or.inr h80.symm) (Or.inr hv)
  -- hexagon c0 c8 c7 c6 v u
  exact step1_no_hex G hg (by simp [hc.1.eq_iff, hn.1, hn.2, hn.1.symm, hn.2.symm, hu7, hu6,
      hv0, hv8, hu7.symm, hu6.symm, hv0.symm, hv8.symm, hu.ne, hu.ne.symm, hv.ne, hv.ne.symm,
      huv.ne, huv.ne.symm]) h80.symm h78.symm h67.symm hv huv.symm hu.symm

lemma step1_p36 (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {u v : V} (hu : G.Adj (c 3) u) (hv : G.Adj (c 6) v) (huv : G.Adj u v) :
    u = c 4 ∨ v = c 5 := by
  by_contra hn
  push_neg at hn
  obtain ⟨h01, h12, h23, h34, h45, h56, h67, h78, h80⟩ := step1_adjs G hc
  have hb (x y : V) (hx : ClosedAdjacent G (c 3) x) (hy : ClosedAdjacent G (c 6) y) : x ≠ y :=
    step1_blk G hD hc.2.2.2.1 hc.2.2.2.2 (hc.1.ne (by decide)) hx hy
  have hu5 := hb u (c 5) (Or.inr hu) (Or.inr h56.symm)
  have hu6 := hb u (c 6) (Or.inr hu) (Or.inl rfl)
  have hv3 := hb (c 3) v (Or.inl rfl) (Or.inr hv)
  have hv4 := hb (c 4) v (Or.inr h34) (Or.inr hv)
  -- hexagon c3 c4 c5 c6 v u
  exact step1_no_hex G hg (by simp [hc.1.eq_iff, hn.1, hn.2, hn.1.symm, hn.2.symm, hu5, hu6,
      hv3, hv4, hu5.symm, hu6.symm, hv3.symm, hv4.symm, hu.ne, hu.ne.symm, hv.ne, hv.ne.symm,
      huv.ne, huv.ne.symm]) h34 h45 h56 hv huv.symm hu.symm

/-- Edges between two non-center vertices of the removed blocks are ve-dominated by `T`. -/
lemma step1_vedom_nc (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {t : V} {u v : V} (huv : G.Adj u v)
    (hu : G.Adj (c 0) u ∨ G.Adj (c 3) u ∨ G.Adj (c 6) u)
    (hv : G.Adj (c 0) v ∨ G.Adj (c 3) v ∨ G.Adj (c 6) v) :
    ∃ w ∈ ExchangeRetained D c ∪ ExchangeInserted c t, VeDominates G w u v := by
  obtain ⟨h01, h12, h23, h34, h45, h56, h67, h78, h80⟩ := step1_adjs G hc
  have hT1 : c 1 ∈ ExchangeRetained D c ∪ ExchangeInserted c t :=
    Set.mem_union_right _ (by simp [ExchangeInserted])
  have hT8 : c 8 ∈ ExchangeRetained D c ∪ ExchangeInserted c t :=
    Set.mem_union_right _ (by simp [ExchangeInserted])
  have hT4 : c 4 ∈ ExchangeRetained D c ∪ ExchangeInserted c t :=
    Set.mem_union_right _ (by simp [ExchangeInserted])
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  · exact (no_triangle G hg hu huv hv.symm).elim
  · rcases step1_p03 G hg hD hc hu hv huv with h | h
    · exact ⟨c 1, hT1, Or.inl h.symm⟩
    · exact ⟨c 1, hT1, Or.inr (Or.inr (Or.inr (h ▸ h12)))⟩
  · rcases step1_p06 G hg hD hc hu hv huv with h | h
    · exact ⟨c 8, hT8, Or.inl h.symm⟩
    · exact ⟨c 8, hT8, Or.inr (Or.inr (Or.inr (h ▸ h78.symm)))⟩
  · rcases step1_p03 G hg hD hc hv hu huv.symm with h | h
    · exact ⟨c 1, hT1, Or.inr (Or.inl h.symm)⟩
    · exact ⟨c 1, hT1, Or.inr (Or.inr (Or.inl (h ▸ h12)))⟩
  · exact (no_triangle G hg hu huv hv.symm).elim
  · rcases step1_p36 G hg hD hc hu hv huv with h | h
    · exact ⟨c 4, hT4, Or.inl h.symm⟩
    · exact ⟨c 4, hT4, Or.inr (Or.inr (Or.inr (h ▸ h45)))⟩
  · rcases step1_p06 G hg hD hc hv hu huv.symm with h | h
    · exact ⟨c 8, hT8, Or.inr (Or.inl h.symm)⟩
    · exact ⟨c 8, hT8, Or.inr (Or.inr (Or.inl (h ▸ h78.symm)))⟩
  · rcases step1_p36 G hg hD hc hv hu huv.symm with h | h
    · exact ⟨c 4, hT4, Or.inr (Or.inl h.symm)⟩
    · exact ⟨c 4, hT4, Or.inr (Or.inr (Or.inl (h ▸ h45)))⟩
  · exact (no_triangle G hg hu huv hv.symm).elim

/-- A center among `c 0, c 3, c 6` has a neighbor in `T`. -/
lemma step1_center_cov (G : SimpleGraph V) {D : Set V} {c : Fin 9 → V}
    (hc : IsAlignedNineCycle G D c) {t : V} (ht : G.Adj (c 6) t) {x : V}
    (hx : x = c 0 ∨ x = c 3 ∨ x = c 6) :
    ∃ w ∈ ExchangeRetained D c ∪ ExchangeInserted c t, G.Adj w x := by
  obtain ⟨h01, h12, h23, h34, h45, h56, h67, h78, h80⟩ := step1_adjs G hc
  rcases hx with rfl | rfl | rfl
  · exact ⟨c 1, Set.mem_union_right _ (by simp [ExchangeInserted]), h01.symm⟩
  · exact ⟨c 4, Set.mem_union_right _ (by simp [ExchangeInserted]), h34.symm⟩
  · exact ⟨t, Set.mem_union_right _ (by simp [ExchangeInserted]), ht.symm⟩

lemma step1_vedom (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {t : V} (ht : G.Adj (c 6) t) :
    IsVeDominating G (ExchangeRetained D c ∪ ExchangeInserted c t) := by
  intro u v huv
  obtain ⟨hu, ⟨huD, huu⟩, -⟩ := hD u
  obtain ⟨hv, ⟨hvD, hvv⟩, -⟩ := hD v
  by_cases hur : hu ∈ ({c 0, c 3, c 6} : Set V)
  swap
  · refine ⟨hu, Set.mem_union_left _ ⟨huD, hur⟩, ?_⟩
    rcases huu with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  by_cases hvr : hv ∈ ({c 0, c 3, c 6} : Set V)
  swap
  · refine ⟨hv, Set.mem_union_left _ ⟨hvD, hvr⟩, ?_⟩
    rcases hvv with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hur hvr
  rcases huu with h | hu'
  · obtain ⟨w, hw, hwu⟩ := step1_center_cov G hc ht (x := u) (by rw [← h]; exact hur)
    exact ⟨w, hw, Or.inr (Or.inr (Or.inl hwu))⟩
  rcases hvv with h | hv'
  · obtain ⟨w, hw, hwv⟩ := step1_center_cov G hc ht (x := v) (by rw [← h]; exact hvr)
    exact ⟨w, hw, Or.inr (Or.inr (Or.inr hwv))⟩
  apply step1_vedom_nc G hg hD hc huv
  · rcases hur with rfl | rfl | rfl
    exacts [Or.inl hu', Or.inr (Or.inl hu'), Or.inr (Or.inr hu')]
  · rcases hvr with rfl | rfl | rfl
    exacts [Or.inl hv', Or.inr (Or.inl hv'), Or.inr (Or.inr hv')]

lemma step1_priv1 (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {t : V} (ht : G.Adj (c 6) t) (htq : t ≠ c 5) (hty : t ≠ c 7) :
    IsPrivateEdge G (ExchangeRetained D c ∪ ExchangeInserted c t) (c 1) (c 1) (c 2) := by
  obtain ⟨h01, h12, h23, h34, h45, h56, h67, h78, h80⟩ := step1_adjs G hc
  obtain ⟨n18, n14, n84, n82, n42, n17, n47, n13, n83⟩ := step1_chords G hg hc
  obtain ⟨t1, t2, t8, t7, t4, t3⟩ := step1_tchords G hg hD hc ht htq hty
  obtain ⟨htn, htn'⟩ := step1_t_ne G hD hc ht htq hty
  refine ⟨h12, Or.inl rfl, ?_⟩
  intro w hw hwv
  rcases hw with hw | hw
  · exact (step1_ret_nodom G hD hc hw (step1_inblk_cyc G hc 1)
      (step1_inblk_cyc G hc 2) hwv).elim
  · simp only [ExchangeInserted, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rfl
    · exfalso
      rcases hwv with h | h | h | h
      · exact hc.1.ne (by decide) h
      · exact hc.1.ne (by decide) h
      · exact n18 h.symm
      · exact n82 h
    · exfalso
      rcases hwv with h | h | h | h
      · exact hc.1.ne (by decide) h
      · exact hc.1.ne (by decide) h
      · exact n14 h.symm
      · exact n42 h
    · exfalso
      rcases hwv with h | h | h | h
      · exact htn 1 h
      · exact htn 2 h
      · exact t1 h
      · exact t2 h

lemma step1_priv8 (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {t : V} (ht : G.Adj (c 6) t) (htq : t ≠ c 5) (hty : t ≠ c 7) :
    IsPrivateEdge G (ExchangeRetained D c ∪ ExchangeInserted c t) (c 8) (c 8) (c 7) := by
  obtain ⟨h01, h12, h23, h34, h45, h56, h67, h78, h80⟩ := step1_adjs G hc
  obtain ⟨n18, n14, n84, n82, n42, n17, n47, n13, n83⟩ := step1_chords G hg hc
  obtain ⟨t1, t2, t8, t7, t4, t3⟩ := step1_tchords G hg hD hc ht htq hty
  obtain ⟨htn, htn'⟩ := step1_t_ne G hD hc ht htq hty
  refine ⟨h78.symm, Or.inl rfl, ?_⟩
  intro w hw hwv
  rcases hw with hw | hw
  · exact (step1_ret_nodom G hD hc hw (step1_inblk_cyc G hc 8)
      (step1_inblk_cyc G hc 7) hwv).elim
  · simp only [ExchangeInserted, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exfalso
      rcases hwv with h | h | h | h
      · exact hc.1.ne (by decide) h
      · exact hc.1.ne (by decide) h
      · exact n18 h
      · exact n17 h
    · rfl
    · exfalso
      rcases hwv with h | h | h | h
      · exact hc.1.ne (by decide) h
      · exact hc.1.ne (by decide) h
      · exact n84 h.symm
      · exact n47 h
    · exfalso
      rcases hwv with h | h | h | h
      · exact htn 8 h
      · exact htn 7 h
      · exact t8 h
      · exact t7 h

lemma step1_priv4 (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {t : V} (ht : G.Adj (c 6) t) (htq : t ≠ c 5) (hty : t ≠ c 7) :
    IsPrivateEdge G (ExchangeRetained D c ∪ ExchangeInserted c t) (c 4) (c 3) (c 4) := by
  obtain ⟨h01, h12, h23, h34, h45, h56, h67, h78, h80⟩ := step1_adjs G hc
  obtain ⟨n18, n14, n84, n82, n42, n17, n47, n13, n83⟩ := step1_chords G hg hc
  obtain ⟨t1, t2, t8, t7, t4, t3⟩ := step1_tchords G hg hD hc ht htq hty
  obtain ⟨htn, htn'⟩ := step1_t_ne G hD hc ht htq hty
  refine ⟨h34, Or.inr (Or.inl rfl), ?_⟩
  intro w hw hwv
  rcases hw with hw | hw
  · exact (step1_ret_nodom G hD hc hw (step1_inblk_cyc G hc 3)
      (step1_inblk_cyc G hc 4) hwv).elim
  · simp only [ExchangeInserted, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exfalso
      rcases hwv with h | h | h | h
      · exact hc.1.ne (by decide) h
      · exact hc.1.ne (by decide) h
      · exact n13 h
      · exact n14 h
    · exfalso
      rcases hwv with h | h | h | h
      · exact hc.1.ne (by decide) h
      · exact hc.1.ne (by decide) h
      · exact n83 h
      · exact n84 h
    · rfl
    · exfalso
      rcases hwv with h | h | h | h
      · exact htn 3 h
      · exact htn 4 h
      · exact t3 h
      · exact t4 h

lemma step1_privt (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {t : V} (ht : G.Adj (c 6) t) (htq : t ≠ c 5) (hty : t ≠ c 7) :
    IsPrivateEdge G (ExchangeRetained D c ∪ ExchangeInserted c t) t (c 6) t := by
  obtain ⟨h01, h12, h23, h34, h45, h56, h67, h78, h80⟩ := step1_adjs G hc
  obtain ⟨t1, t2, t8, t7, t4, t3⟩ := step1_tchords G hg hD hc ht htq hty
  obtain ⟨htn, htn'⟩ := step1_t_ne G hD hc ht htq hty
  have hb06 (x y : V) (hx : ClosedAdjacent G (c 0) x) (hy : ClosedAdjacent G (c 6) y) : x ≠ y :=
    step1_blk G hD hc.2.2.1 hc.2.2.2.2 (hc.1.ne (by decide)) hx hy
  have hb36 (x y : V) (hx : ClosedAdjacent G (c 3) x) (hy : ClosedAdjacent G (c 6) y) : x ≠ y :=
    step1_blk G hD hc.2.2.2.1 hc.2.2.2.2 (hc.1.ne (by decide)) hx hy
  refine ⟨ht, Or.inr (Or.inl rfl), ?_⟩
  intro w hw hwv
  rcases hw with hw | hw
  · exact (step1_ret_nodom G hD hc hw (step1_inblk_cyc G hc 6)
      (Or.inr (Or.inr (Or.inr ht))) hwv).elim
  · simp only [ExchangeInserted, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exfalso
      rcases hwv with h | h | h | h
      · exact hc.1.ne (by decide) h
      · exact htn' 1 h
      · exact hb06 _ _ (Or.inr h01) (Or.inr h.symm) rfl
      · exact t1 h.symm
    · exfalso
      rcases hwv with h | h | h | h
      · exact hc.1.ne (by decide) h
      · exact htn' 8 h
      · exact hb06 _ _ (Or.inr h80.symm) (Or.inr h.symm) rfl
      · exact t8 h.symm
    · exfalso
      rcases hwv with h | h | h | h
      · exact hc.1.ne (by decide) h
      · exact htn' 4 h
      · exact hb36 _ _ (Or.inr h34) (Or.inr h.symm) rfl
      · exact t4 h.symm
    · rfl

lemma step1_priv_mono (G : SimpleGraph V) {S S' : Set V} {v a b : V}
    (h : IsPrivateEdge G S v a b) (hS : S' ⊆ S) : IsPrivateEdge G S' v a b :=
  ⟨h.1, h.2.1, fun w hw hwv => h.2.2 w (hS hw) hwv⟩

lemma step1_min (G : SimpleGraph V) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {t : V} (ht : G.Adj (c 6) t)
    (hi : G.IsIndepSet (ExchangeRetained D c ∪ ExchangeInserted c t))
    (hd : IsVeDominating G (ExchangeRetained D c ∪ ExchangeInserted c t))
    (p1 : IsPrivateEdge G (ExchangeRetained D c ∪ ExchangeInserted c t) (c 1) (c 1) (c 2))
    (p8 : IsPrivateEdge G (ExchangeRetained D c ∪ ExchangeInserted c t) (c 8) (c 8) (c 7))
    (p4 : IsPrivateEdge G (ExchangeRetained D c ∪ ExchangeInserted c t) (c 4) (c 3) (c 4))
    (pt : IsPrivateEdge G (ExchangeRetained D c ∪ ExchangeInserted c t) t (c 6) t) :
    IsMinIndepVeDominating G
      ((ExchangeRetained D c ∪ ExchangeInserted c t) \ ExchangeBlocked G D c t) := by
  apply (minimal_iff_private_edges G _).mpr
  have hTS : ∀ y ∈ ExchangeInserted c t,
      y ∈ (ExchangeRetained D c ∪ ExchangeInserted c t) \ ExchangeBlocked G D c t :=
    fun y hy => ⟨Set.mem_union_right _ hy, fun hb => step1_T_not_ret G hD hc ht hy hb.1⟩
  refine ⟨hi.mono Set.diff_subset, ?_, ?_⟩
  · intro a b hab
    obtain ⟨w, hwS, hwv⟩ := hd a b hab
    by_cases hwB : w ∈ ExchangeBlocked G D c t
    · have hbl : ∀ u, G.Adj w u → ∃ v ∈ ExchangeInserted c t, G.Adj u v := hwB.2
      rcases hwv with h | h | h | h
      · obtain ⟨y, hy, hby⟩ := hbl b (h ▸ hab)
        exact ⟨y, hTS y hy, Or.inr (Or.inr (Or.inr hby.symm))⟩
      · obtain ⟨y, hy, hay⟩ := hbl a (h ▸ hab.symm)
        exact ⟨y, hTS y hy, Or.inr (Or.inr (Or.inl hay.symm))⟩
      · obtain ⟨y, hy, hay⟩ := hbl a h
        exact ⟨y, hTS y hy, Or.inr (Or.inr (Or.inl hay.symm))⟩
      · obtain ⟨y, hy, hby⟩ := hbl b h
        exact ⟨y, hTS y hy, Or.inr (Or.inr (Or.inr hby.symm))⟩
    · exact ⟨w, ⟨hwS, hwB⟩, hwv⟩
  · intro v hv
    obtain ⟨hvS, hvB⟩ := hv
    rcases hvS with hvR | hvT
    · have hex : ∃ u, G.Adj v u ∧ ∀ y ∈ ExchangeInserted c t, ¬ G.Adj u y := by
        by_contra hn
        push_neg at hn
        exact hvB (by simp only [ExchangeBlocked, Set.mem_setOf_eq]; exact ⟨hvR, hn⟩)
      obtain ⟨u, hvu, hu⟩ := hex
      have hvD : v ∈ D := hvR.1
      refine ⟨v, u, hvu, Or.inl rfl, ?_⟩
      intro w hw hwv
      rcases hw.1 with hwR | hwT
      · have hwD : w ∈ D := hwR.1
        rcases hwv with h | h | h | h
        · exact h
        · exact (hD u).unique ⟨hwD, Or.inl h⟩ ⟨hvD, Or.inr hvu⟩
        · exact (hD v).unique ⟨hwD, Or.inr h⟩ ⟨hvD, Or.inl rfl⟩
        · exact (hD u).unique ⟨hwD, Or.inr h⟩ ⟨hvD, Or.inr hvu⟩
      · exfalso
        have hwb := step1_T_inblk G hc ht hwT
        rcases hwv with h | h | h | h
        · exact step1_T_not_ret G hD hc ht hwT (by rw [h]; exact hvR)
        · exact step1_ret_far G hD hc hvR hwb (Or.inr (by rw [h]; exact hvu))
        · exact step1_ret_far G hD hc hvR hwb (Or.inr h.symm)
        · exact hu w hwT h.symm
    · have hsub : (ExchangeRetained D c ∪ ExchangeInserted c t) \ ExchangeBlocked G D c t ⊆
          ExchangeRetained D c ∪ ExchangeInserted c t := Set.diff_subset
      simp only [ExchangeInserted, Set.mem_insert_iff, Set.mem_singleton_iff] at hvT
      rcases hvT with rfl | rfl | rfl | rfl
      · exact ⟨_, _, step1_priv_mono G p1 hsub⟩
      · exact ⟨_, _, step1_priv_mono G p8 hsub⟩
      · exact ⟨_, _, step1_priv_mono G p4 hsub⟩
      · exact ⟨_, _, step1_priv_mono G pt hsub⟩

lemma step1_card [Fintype V] (G : SimpleGraph V) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {t : V} (ht : G.Adj (c 6) t) (htq : t ≠ c 5) (hty : t ≠ c 7) :
    ((ExchangeRetained D c ∪ ExchangeInserted c t) \ ExchangeBlocked G D c t).ncard +
      (ExchangeBlocked G D c t).ncard = D.ncard + 1 := by
  have hBS : ExchangeBlocked G D c t ⊆ ExchangeRetained D c ∪ ExchangeInserted c t :=
    fun h hh => Set.mem_union_left _ hh.1
  rw [Set.ncard_sdiff_add_ncard_of_subset hBS]
  have hdisj : Disjoint (ExchangeRetained D c) (ExchangeInserted c t) :=
    Set.disjoint_left.mpr fun x hx hxT => step1_T_not_ret G hD hc ht hxT hx
  rw [Set.ncard_union_eq hdisj]
  have hK : ({c 0, c 3, c 6} : Set V) ⊆ D := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    exacts [hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2]
  have h1 := Set.ncard_sdiff_add_ncard_of_subset hK
  have h3 : ({c 0, c 3, c 6} : Set V).ncard = 3 := by
    rw [Set.ncard_eq_three]
    exact ⟨c 0, c 3, c 6, hc.1.ne (by decide), hc.1.ne (by decide), hc.1.ne (by decide), rfl⟩
  have h1' : (ExchangeRetained D c).ncard + 3 = D.ncard := by
    rw [← h3]; exact h1
  obtain ⟨htn, htn'⟩ := step1_t_ne G hD hc ht htq hty
  have a1 : c 1 ∉ ({c 8, c 4, t} : Set V) := by simp [hc.1.eq_iff, htn']
  have a2 : c 8 ∉ ({c 4, t} : Set V) := by simp [hc.1.eq_iff, htn']
  have h4 : (ExchangeInserted c t).ncard = 4 := by
    show ({c 1, c 8, c 4, t} : Set V).ncard = 4
    rw [Set.ncard_insert_of_notMem a1, Set.ncard_insert_of_notMem a2,
      Set.ncard_pair (htn' 4)]
  omega

lemma step1_bad_same (G : SimpleGraph V) (hg : 8 ≤ G.girth) {h u w a : V}
    (hha : h ≠ a) (huw : u ≠ w) (hu : G.Adj h u) (hw : G.Adj h w)
    (hau : G.Adj a u) (haw : G.Adj a w) : False :=
  step1_no_quad G hg (by simp [huw, hha, hha.symm, huw.symm, hau.ne, hau.ne.symm, haw.ne,
    haw.ne.symm, hu.ne, hu.ne.symm, hw.ne, hw.ne.symm]) hu hau.symm haw hw.symm

lemma step1_bad18 (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {t : V} (ht : G.Adj (c 6) t) {h u w : V} (hh : h ∈ ExchangeRetained D c)
    (hu : G.Adj h u) (hw : G.Adj h w) (hau : G.Adj (c 1) u) (hbw : G.Adj (c 8) w) :
    False := by
  obtain ⟨h01, h12, h23, h34, h45, h56, h67, h78, h80⟩ := step1_adjs G hc
  obtain ⟨hh1, hh2, -, -⟩ := step1_ret_ne G hD hc ht hh (Or.inl rfl)
  obtain ⟨hu1, hu2, -, -⟩ := step1_ret_ne G hD hc ht hh (Or.inr hu)
  obtain ⟨hw1, hw2, -, -⟩ := step1_ret_ne G hD hc ht hh (Or.inr hw)
  by_cases huw : u = w
  · subst huw
    exact step1_no_quad G hg (by simp [hc.1.eq_iff, hu1, hu2])
      hau.symm h01.symm h80.symm hbw
  · exact step1_no_hex G hg (by simp [hc.1.eq_iff, hu1, hu2, hh1, hh2, hw1, hw2, huw,
      Ne.symm huw, hu.ne, hu.ne.symm, hw.ne, hw.ne.symm])
      h01 hau hu.symm hw hbw.symm h80

lemma step1_bad14 (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {t : V} (ht : G.Adj (c 6) t) {h u w : V} (hh : h ∈ ExchangeRetained D c)
    (hu : G.Adj h u) (hw : G.Adj h w) (hau : G.Adj (c 1) u) (hpw : G.Adj (c 4) w) :
    False := by
  obtain ⟨h01, h12, h23, h34, h45, h56, h67, h78, h80⟩ := step1_adjs G hc
  obtain ⟨hh1, hh2, -, -⟩ := step1_ret_ne G hD hc ht hh (Or.inl rfl)
  obtain ⟨hu1, hu2, -, -⟩ := step1_ret_ne G hD hc ht hh (Or.inr hu)
  obtain ⟨hw1, hw2, -, -⟩ := step1_ret_ne G hD hc ht hh (Or.inr hw)
  by_cases huw : u = w
  · subst huw
    exact no_pentagon G hg (by simp [hc.1.eq_iff, hu1, hu2])
      h12 h23 h34 hpw hau.symm
  · exact step1_no_hept G hg (by simp [hc.1.eq_iff, hu1, hu2, hh1, hh2, hw1, hw2, huw,
      Ne.symm huw, hu.ne, hu.ne.symm, hw.ne, hw.ne.symm])
      h12 h23 h34 hpw hw.symm hu hau.symm

lemma step1_bad8t (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {t : V} (ht : G.Adj (c 6) t) (htq : t ≠ c 5) (hty : t ≠ c 7) {h u w : V}
    (hh : h ∈ ExchangeRetained D c)
    (hu : G.Adj h u) (hw : G.Adj h w) (hbu : G.Adj (c 8) u) (htw : G.Adj t w) :
    False := by
  obtain ⟨h01, h12, h23, h34, h45, h56, h67, h78, h80⟩ := step1_adjs G hc
  obtain ⟨htn, htn'⟩ := step1_t_ne G hD hc ht htq hty
  obtain ⟨hh1, hh2, hh3, hh4⟩ := step1_ret_ne G hD hc ht hh (Or.inl rfl)
  obtain ⟨hu1, hu2, hu3, hu4⟩ := step1_ret_ne G hD hc ht hh (Or.inr hu)
  obtain ⟨hw1, hw2, hw3, hw4⟩ := step1_ret_ne G hD hc ht hh (Or.inr hw)
  by_cases huw : u = w
  · subst huw
    exact no_pentagon G hg (by simp [hc.1.eq_iff, hu1, hu2, hu3, hu4, htn, htn'])
      h78.symm h67.symm ht htw hbu.symm
  · exact step1_no_hept G hg (by simp [hc.1.eq_iff, hu1, hu2, hh1, hh2, hw1, hw2, huw,
      Ne.symm huw, hu.ne, hu.ne.symm, hw.ne, hw.ne.symm, htn, htn', hu3, hu4, hh3, hh4,
      hw3, hw4])
      h78.symm h67.symm ht htw hw.symm hu hbu.symm

lemma step1_bad4t (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {t : V} (ht : G.Adj (c 6) t) (htq : t ≠ c 5) (hty : t ≠ c 7) {h u w : V}
    (hh : h ∈ ExchangeRetained D c)
    (hu : G.Adj h u) (hw : G.Adj h w) (hpu : G.Adj (c 4) u) (htw : G.Adj t w) :
    False := by
  obtain ⟨h01, h12, h23, h34, h45, h56, h67, h78, h80⟩ := step1_adjs G hc
  obtain ⟨htn, htn'⟩ := step1_t_ne G hD hc ht htq hty
  obtain ⟨hh1, hh2, hh3, hh4⟩ := step1_ret_ne G hD hc ht hh (Or.inl rfl)
  obtain ⟨hu1, hu2, hu3, hu4⟩ := step1_ret_ne G hD hc ht hh (Or.inr hu)
  obtain ⟨hw1, hw2, hw3, hw4⟩ := step1_ret_ne G hD hc ht hh (Or.inr hw)
  by_cases huw : u = w
  · subst huw
    exact no_pentagon G hg (by simp [hc.1.eq_iff, hu1, hu2, hu3, hu4, htn, htn'])
      h45 h56 ht htw hpu.symm
  · exact step1_no_hept G hg (by simp [hc.1.eq_iff, hu1, hu2, hh1, hh2, hw1, hw2, huw,
      Ne.symm huw, hu.ne, hu.ne.symm, hw.ne, hw.ne.symm, htn, htn', hu3, hu4, hh3, hh4,
      hw3, hw4])
      h45 h56 ht htw hw.symm hu hpu.symm

lemma step1_two_nbrs [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, 2 ≤ G.degree v) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {t : V} (ht : G.Adj (c 6) t) (htq : t ≠ c 5) (hty : t ≠ c 7) {h : V}
    (hh : h ∈ ExchangeRetained D c)
    (hbl : ∀ u, G.Adj h u → ∃ v ∈ ExchangeInserted c t, G.Adj u v) :
    ∃ u v, u ≠ v ∧ G.Adj h u ∧ G.Adj h v ∧
      ((G.Adj (c 1) u ∧ G.Adj t v) ∨ (G.Adj (c 8) u ∧ G.Adj (c 4) v)) := by
  obtain ⟨hh1, -, hh3, -⟩ := step1_ret_ne G hD hc ht hh (Or.inl rfl)
  have h2 : 1 < (G.neighborFinset h).card := by
    rw [G.card_neighborFinset_eq_degree]
    have := hdeg h
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
  rw [SimpleGraph.mem_neighborFinset] at hu hv
  obtain ⟨α, hα, huα⟩ := hbl u hu
  obtain ⟨β, hβ, hvβ⟩ := hbl v hv
  simp only [ExchangeInserted, Set.mem_insert_iff, Set.mem_singleton_iff] at hα hβ
  rcases hα with rfl | rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl | rfl
  · exact (step1_bad_same G hg (hh1 1) huv hu hv huα.symm hvβ.symm).elim
  · exact (step1_bad18 G hg hD hc ht hh hu hv huα.symm hvβ.symm).elim
  · exact (step1_bad14 G hg hD hc ht hh hu hv huα.symm hvβ.symm).elim
  · exact ⟨u, v, huv, hu, hv, Or.inl ⟨huα.symm, hvβ.symm⟩⟩
  · exact (step1_bad18 G hg hD hc ht hh hv hu hvβ.symm huα.symm).elim
  · exact (step1_bad_same G hg (hh1 8) huv hu hv huα.symm hvβ.symm).elim
  · exact ⟨u, v, huv, hu, hv, Or.inr ⟨huα.symm, hvβ.symm⟩⟩
  · exact (step1_bad8t G hg hD hc ht htq hty hh hu hv huα.symm hvβ.symm).elim
  · exact (step1_bad14 G hg hD hc ht hh hv hu hvβ.symm huα.symm).elim
  · exact ⟨v, u, Ne.symm huv, hv, hu, Or.inr ⟨hvβ.symm, huα.symm⟩⟩
  · exact (step1_bad_same G hg (hh1 4) huv hu hv huα.symm hvβ.symm).elim
  · exact (step1_bad4t G hg hD hc ht htq hty hh hu hv huα.symm hvβ.symm).elim
  · exact ⟨v, u, Ne.symm huv, hv, hu, Or.inl ⟨hvβ.symm, huα.symm⟩⟩
  · exact (step1_bad8t G hg hD hc ht htq hty hh hv hu hvβ.symm huα.symm).elim
  · exact (step1_bad4t G hg hD hc ht htq hty hh hv hu hvβ.symm huα.symm).elim
  · exact (step1_bad_same G hg hh3 huv hu hv huα.symm hvβ.symm).elim

lemma step1_only_two (G : SimpleGraph V) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {t : V} (ht : G.Adj (c 6) t) (htq : t ≠ c 5) (hty : t ≠ c 7) {h : V}
    (hh : h ∈ ExchangeRetained D c)
    (hbl : ∀ u, G.Adj h u → ∃ v ∈ ExchangeInserted c t, G.Adj u v)
    {u v : V} (hu : G.Adj h u) (hv : G.Adj h v)
    (hcase : (G.Adj (c 1) u ∧ G.Adj t v) ∨ (G.Adj (c 8) u ∧ G.Adj (c 4) v))
    (x : V) (hx : G.Adj h x) : x = u ∨ x = v := by
  obtain ⟨hh1, -, hh3, -⟩ := step1_ret_ne G hD hc ht hh (Or.inl rfl)
  by_contra hn
  push_neg at hn
  obtain ⟨γ, hγ, hxγ⟩ := hbl x hx
  simp only [ExchangeInserted, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
  rcases hcase with ⟨hau, htv⟩ | ⟨hbu, hpv⟩
  · rcases hγ with rfl | rfl | rfl | rfl
    · exact step1_bad_same G hg (hh1 1) (Ne.symm hn.1) hu hx hau hxγ.symm
    · exact step1_bad18 G hg hD hc ht hh hu hx hau hxγ.symm
    · exact step1_bad14 G hg hD hc ht hh hu hx hau hxγ.symm
    · exact step1_bad_same G hg hh3 (Ne.symm hn.2) hv hx htv hxγ.symm
  · rcases hγ with rfl | rfl | rfl | rfl
    · exact step1_bad18 G hg hD hc ht hh hx hu hxγ.symm hbu
    · exact step1_bad_same G hg (hh1 8) (Ne.symm hn.1) hu hx hbu hxγ.symm
    · exact step1_bad_same G hg (hh1 4) (Ne.symm hn.2) hv hx hpv hxγ.symm
    · exact step1_bad8t G hg hD hc ht htq hty hh hu hx hbu hxγ.symm

lemma step1_blocked_shape [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, 2 ≤ G.degree v) (hg : 8 ≤ G.girth) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    {t : V} (ht : G.Adj (c 6) t) (htq : t ≠ c 5) (hty : t ≠ c 7) :
    ∀ h ∈ ExchangeBlocked G D c t, G.degree h = 2 ∧ ∃ u v, u ≠ v ∧
      G.neighborSet h = {u, v} ∧
      ((G.Adj (c 1) u ∧ G.Adj t v) ∨ (G.Adj (c 8) u ∧ G.Adj (c 4) v)) := by
  classical
  intro h hB
  have hh : h ∈ ExchangeRetained D c := hB.1
  have hbl : ∀ u, G.Adj h u → ∃ v ∈ ExchangeInserted c t, G.Adj u v := hB.2
  obtain ⟨u, v, huv, hu, hv, hcase⟩ :=
    step1_two_nbrs G hdeg hg hD hc ht htq hty hh hbl
  have hN := step1_only_two G hg hD hc ht htq hty hh hbl hu hv hcase
  have hset : G.neighborSet h = {u, v} := by
    ext x
    simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨hN x, by rintro (rfl | rfl) <;> assumption⟩
  refine ⟨?_, u, v, huv, hset, hcase⟩
  have hfin : G.neighborFinset h = {u, v} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hN x, by rintro (rfl | rfl) <;> assumption⟩
  rw [← G.card_neighborFinset_eq_degree, hfin, Finset.card_pair_eq_two_iff.mpr huv]

/-- The geometric part of Step 1, before using uniform cardinality. -/
lemma step1_exchange_geometry [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, 2 ≤ G.degree v) (hg : 8 ≤ G.girth)
    {D : Set V} (hD : IsEfficientDominating G D)
    {c : Fin 9 → V} (hcycle : IsAlignedNineCycle G D c)
    {t : V} (ht : G.Adj (c 6) t) (htq : t ≠ c 5) (hty : t ≠ c 7) :
    let T := ExchangeInserted c t
    let S := ExchangeRetained D c ∪ T
    let B := ExchangeBlocked G D c t
    G.IsIndepSet S ∧ IsVeDominating G S ∧
    IsPrivateEdge G S (c 1) (c 1) (c 2) ∧
    IsPrivateEdge G S (c 8) (c 8) (c 7) ∧
    IsPrivateEdge G S (c 4) (c 3) (c 4) ∧
    IsPrivateEdge G S t (c 6) t ∧
    IsMinIndepVeDominating G (S \ B) ∧ (S \ B).ncard + B.ncard = D.ncard + 1 ∧
    ∀ h ∈ B, G.degree h = 2 ∧ ∃ u v, u ≠ v ∧
      G.neighborSet h = {u, v} ∧
      ((G.Adj (c 1) u ∧ G.Adj t v) ∨ (G.Adj (c 8) u ∧ G.Adj (c 4) v)) := by
  dsimp only
  have hi := step1_indep G hg hD hcycle ht htq hty
  have hd := step1_vedom G hg hD hcycle ht
  have p1 := step1_priv1 G hg hD hcycle ht htq hty
  have p8 := step1_priv8 G hg hD hcycle ht htq hty
  have p4 := step1_priv4 G hg hD hcycle ht htq hty
  have pt := step1_privt G hg hD hcycle ht htq hty
  exact ⟨hi, hd, p1, p8, p4, pt, step1_min G hD hcycle ht hi hd p1 p8 p4 pt,
    step1_card G hD hcycle ht htq hty, step1_blocked_shape G hdeg hg hD hcycle ht htq hty⟩

/-- Step 1: the exchange, its private edges, and the unique blocked center. -/
lemma step1_exchange [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hw : WellVeCovered G) (hdeg : ∀ v, 2 ≤ G.degree v) (hg : 8 ≤ G.girth)
    {D : Set V} (hD : IsEfficientDominating G D)
    {c : Fin 9 → V} (hcycle : IsAlignedNineCycle G D c)
    {t : V} (ht : G.Adj (c 6) t) (htq : t ≠ c 5) (hty : t ≠ c 7) :
    let T := ExchangeInserted c t
    let S := ExchangeRetained D c ∪ T
    let B := ExchangeBlocked G D c t
    G.IsIndepSet S ∧ IsVeDominating G S ∧
    IsPrivateEdge G S (c 1) (c 1) (c 2) ∧
    IsPrivateEdge G S (c 8) (c 8) (c 7) ∧
    IsPrivateEdge G S (c 4) (c 3) (c 4) ∧
    IsPrivateEdge G S t (c 6) t ∧
    IsMinIndepVeDominating G (S \ B) ∧ B.ncard = 1 ∧
    ∀ h ∈ B, G.degree h = 2 ∧ ∃ u v, u ≠ v ∧
      G.neighborSet h = {u, v} ∧
      ((G.Adj (c 1) u ∧ G.Adj t v) ∨ (G.Adj (c 8) u ∧ G.Adj (c 4) v)) := by
  dsimp only
  obtain ⟨hi, hd, ha, hb, hp, htpriv, hmin, hcard, hshape⟩ :=
    step1_exchange_geometry G hdeg hg hD hcycle ht htq hty
  refine ⟨hi, hd, ha, hb, hp, htpriv, hmin, ?_, hshape⟩
  have hbase := efficient_minimal G (fun v => by have := hdeg v; omega) hD
  have heq := hw _ _ hmin hbase
  omega

lemma efficient_blocks_disjoint (G : SimpleGraph V) {D : Set V}
    (hD : IsEfficientDominating G D) {a b x y : V}
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b)
    (hax : ClosedAdjacent G a x) (hby : ClosedAdjacent G b y) : x ≠ y := by
  rintro rfl
  exact hab ((hD x).unique ⟨ha, hax⟩ ⟨hb, hby⟩)

lemma aligned_vertex_center (G : SimpleGraph V) {D : Set V} {c : Fin 9 → V}
    (hc : IsAlignedNineCycle G D c) (i : Fin 9) :
    ∃ d ∈ ({c 0, c 3, c 6} : Set V), d ∈ D ∧ ClosedAdjacent G d (c i) := by
  fin_cases i
  · exact ⟨c 0, by simp, hc.2.2.1, Or.inl rfl⟩
  · exact ⟨c 0, by simp, hc.2.2.1, Or.inr (hc.2.1 0)⟩
  · exact ⟨c 3, by simp, hc.2.2.2.1, Or.inr (hc.2.1 2).symm⟩
  · exact ⟨c 3, by simp, hc.2.2.2.1, Or.inl rfl⟩
  · exact ⟨c 3, by simp, hc.2.2.2.1, Or.inr (hc.2.1 3)⟩
  · exact ⟨c 6, by simp, hc.2.2.2.2, Or.inr (hc.2.1 5).symm⟩
  · exact ⟨c 6, by simp, hc.2.2.2.2, Or.inl rfl⟩
  · exact ⟨c 6, by simp, hc.2.2.2.2, Or.inr (hc.2.1 6)⟩
  · exact ⟨c 0, by simp, hc.2.2.1, Or.inr (hc.2.1 8).symm⟩

lemma retained_block_outside_cycle (G : SimpleGraph V) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V}
    (hc : IsAlignedNineCycle G D c) {h u : V} (hh : h ∈ ExchangeRetained D c)
    (hhu : ClosedAdjacent G h u) (i : Fin 9) : u ≠ c i := by
  obtain ⟨d, hd, hdD, hdi⟩ := aligned_vertex_center G hc i
  apply efficient_blocks_disjoint G hD hh.1 hdD _ hhu hdi
  intro heq
  exact hh.2 (heq ▸ hd)

lemma aligned_reverse (G : SimpleGraph V) {D : Set V} {c : Fin 9 → V}
    (hc : IsAlignedNineCycle G D c) : IsAlignedNineCycle G D (fun i => c (-i)) := by
  refine ⟨fun _ _ h => neg_injective (hc.1 h), ?_, hc.2.2.1,
    hc.2.2.2.2, hc.2.2.2.1⟩
  intro i
  have hi : -(i + 1) + 1 = -i := by simp [add_assoc]
  simpa only [hi] using (hc.2.1 (-(i + 1))).symm

lemma extra_neighbor_outside_cycle (G : SimpleGraph V) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V}
    (hc : IsAlignedNineCycle G D c) {t : V}
    (ht : G.Adj (c 6) t) (ht5 : t ≠ c 5) (ht7 : t ≠ c 7) :
    ∀ i, t ≠ c i := by
  have h0 (x : V) (hx : ClosedAdjacent G (c 0) x) : t ≠ x :=
    efficient_blocks_disjoint G hD hc.2.2.2.2 hc.2.2.1
      (hc.1.ne (by decide)) (Or.inr ht) hx
  have h3 (x : V) (hx : ClosedAdjacent G (c 3) x) : t ≠ x :=
    efficient_blocks_disjoint G hD hc.2.2.2.2 hc.2.2.2.1
      (hc.1.ne (by decide)) (Or.inr ht) hx
  intro i
  fin_cases i
  · exact h0 _ (Or.inl rfl)
  · exact h0 _ (Or.inr (hc.2.1 0))
  · exact h3 _ (Or.inr (hc.2.1 2).symm)
  · exact h3 _ (Or.inl rfl)
  · exact h3 _ (Or.inr (hc.2.1 3))
  · exact ht5
  · exact ht.ne.symm
  · exact ht7
  · exact h0 _ (Or.inr (hc.2.1 8).symm)

lemma cycle_degree_two_spanning [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {a : V} {p : G.Walk a a} (hp : p.IsCycle)
    (hdeg : ∀ x ∈ p.support, G.degree x = 2) : ∀ x, x ∈ p.support := by
  classical
  have hN : ∀ x ∈ p.support, p.toSubgraph.neighborSet x = G.neighborSet x := by
    intro x hx
    apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
    rw [hp.ncard_neighborSet_toSubgraph_eq_two hx, Set.ncard_eq_toFinset_card']
    change G.degree x ≤ 2
    exact (hdeg x hx).le
  have hwalk {x y : V} (q : G.Walk x y) : x ∈ p.support → y ∈ p.support := by
    induction q with
    | nil => exact id
    | @cons x z y hxz q ih =>
      intro hx
      apply ih
      have hz : p.toSubgraph.Adj x z := by
        change z ∈ p.toSubgraph.neighborSet x
        rw [hN x hx]
        exact hxz
      exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hz.symm)
  intro x
  obtain ⟨q⟩ := hconn a x
  exact hwalk q p.start_mem_support

lemma cycle_length_eq_card_of_spanning [Fintype V] (G : SimpleGraph V)
    {a : V} {p : G.Walk a a} (hp : p.IsCycle) (hall : ∀ x, x ∈ p.support) :
    p.length = Fintype.card V := by
  classical
  apply SimpleGraph.Walk.IsHamiltonianCycle.length_eq
  refine ⟨hp, hp.isPath_tail.isHamiltonian_of_mem ?_⟩
  intro x
  rw [p.support_tail_of_not_nil hp.not_nil]
  rcases p.mem_support_iff.mp (hall x) with rfl | hx
  · exact p.end_mem_tail_support hp.not_nil
  · exact hx

lemma cycle_degree_two_girth [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {a : V} {p : G.Walk a a} (hp : p.IsCycle)
    (hdeg : ∀ x ∈ p.support, G.degree x = 2) : G.girth = p.length := by
  have hall := cycle_degree_two_spanning G hconn hp hdeg
  have hlen := cycle_length_eq_card_of_spanning G hp hall
  have hnot : ¬ G.IsAcyclic := fun h => h p hp
  obtain ⟨b, q, hq, hg⟩ := G.exists_girth_eq_length.mpr hnot
  have hqall := cycle_degree_two_spanning G hconn hq (fun x _ => hdeg x (hall x))
  have hqlen := cycle_length_eq_card_of_spanning G hq hqall
  omega

lemma aligned_degree_two_girth [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Set V} {c : Fin 9 → V}
    (hc : IsAlignedNineCycle G D c) (hdeg : ∀ i, G.degree (c i) = 2) : G.girth = 9 := by
  let p : G.Walk (c 0) (c 0) := .cons (hc.2.1 0) (.cons (hc.2.1 1)
    (.cons (hc.2.1 2) (.cons (hc.2.1 3) (.cons (hc.2.1 4) (.cons (hc.2.1 5)
    (.cons (hc.2.1 6) (.cons (hc.2.1 7) (.cons (hc.2.1 8) .nil))))))))
  have hp : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      simp [p, hc.1.eq_iff]
    · simp [p]
  have hpd : ∀ x ∈ p.support, G.degree x = 2 := by
    intro x hx
    simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hdeg _
  exact cycle_degree_two_girth G hconn hp hpd

lemma no_quadrilateral (G : SimpleGraph V) (hg : 8 ≤ G.girth) {a b c d : V}
    (hn : [b, c, d, a].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hda : G.Adj d a) : False := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      simpa [w] using hn
    · simp [w]
  have := G.girth_le_length hw
  simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

lemma degree_two_neighbors [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d a b : V} (hdeg : G.degree d = 2) (hab : a ≠ b)
    (hda : G.Adj d a) (hdb : G.Adj d b) :
    ∀ x, G.Adj d x ↔ x = a ∨ x = b := by
  classical
  have heq : ({a, b} : Finset V) = G.neighborFinset d := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (G.mem_neighborFinset d _).mpr hda
      · exact (G.mem_neighborFinset d _).mpr hdb
    · simp [hdeg, hab]
  intro x
  rw [← G.mem_neighborFinset d x, ← heq]
  simp

open scoped Classical in
lemma efficient_replacement [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hw : WellVeCovered G) (hdeg : ∀ v, 2 ≤ G.degree v) (hg : 8 ≤ G.girth)
    {D R T : Set V} (hD : IsEfficientDominating G D) (hR : R ⊆ D)
    (hTD : Disjoint T D) (hiT : G.IsIndepSet T)
    (hno : ∀ t ∈ T, ∀ d ∈ D \ R, ¬ G.Adj t d)
    (hcover : ∀ d ∈ R, ∀ x, ClosedAdjacent G d x → ∃ t ∈ T, ClosedAdjacent G t x)
    (hcard : T.ncard = R.ncard) :
    IsEfficientDominating G ((D \ R) ∪ T) ∧
      ∑ v ∈ R.toFinset, G.degree v = ∑ v ∈ T.toFinset, G.degree v := by
  classical
  let F := (D \ R) ∪ T
  have hiD := efficient_independent G hD
  have hiF : G.IsIndepSet F := by
    intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hiD hx.1 hy.1 hxy
    · exact fun h => hno y hy x hx h.symm
    · exact hno x hx y hy
    · exact hiT hx hy hxy
  have hdF : IsDominating G F := by
    intro x
    obtain ⟨d, hd, hdx⟩ := efficient_dominating G hD x
    by_cases hdR : d ∈ R
    · obtain ⟨t, ht, htx⟩ := hcover d hdR x hdx
      exact ⟨t, Or.inr ht, htx⟩
    · exact ⟨d, Or.inl ⟨hd, hdR⟩, hdx⟩
  have hFc : F.ncard = D.ncard := by
    have hdj : Disjoint (D \ R) T := by
      apply Set.disjoint_left.mpr
      exact fun x hx hxt => Set.disjoint_left.mp hTD hxt hx.1
    rw [Set.ncard_union_eq hdj, hcard]
    exact Set.ncard_sdiff_add_ncard_of_subset hR
  have hminD := efficient_minimal G (fun v => by have := hdeg v; omega) hD
  have heff := common_size_dominating_efficient G hw hg hminD hiF hdF hFc
  refine ⟨heff, ?_⟩
  have hDR : D \ F = R := by
    ext x
    have htd : x ∈ T → x ∉ D := fun ht hd => Set.disjoint_left.mp hTD ht hd
    have hrd : x ∈ R → x ∈ D := fun hx => hR hx
    simp only [F, Set.mem_sdiff, Set.mem_union]
    tauto
  have hFT : F \ D = T := by
    ext x
    have htd : x ∈ T → x ∉ D := fun ht hd => Set.disjoint_left.mp hTD ht hd
    simp only [F, Set.mem_sdiff, Set.mem_union]
    tauto
  simpa only [hDR, hFT] using degree_exchange_identity G hD heff hFc.symm

/-- Shifting all three low centers one position forces the three inserted degrees to be two. -/
lemma three_low_shift [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hw : WellVeCovered G) (hdeg : ∀ v, 2 ≤ G.degree v) (hg : 8 ≤ G.girth)
    {D : Set V} (hD : IsEfficientDominating G D)
    {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    (h0 : G.degree (c 0) = 2) (h3 : G.degree (c 3) = 2)
    (h6 : G.degree (c 6) = 2) :
    G.degree (c 1) = 2 ∧ G.degree (c 4) = 2 ∧ G.degree (c 7) = 2 := by
  classical
  let R : Set V := {c 0, c 3, c 6}
  let T : Set V := {c 1, c 4, c 7}
  have hR : R ⊆ D := by
    intro d hd
    rcases hd with rfl | rfl | rfl
    · exact hc.2.2.1
    · exact hc.2.2.2.1
    · exact hc.2.2.2.2
  have hiD := efficient_independent G hD
  have hn1 : c 1 ∉ D := fun h => hiD hc.2.2.1 h (hc.2.1 0).ne (hc.2.1 0)
  have hn4 : c 4 ∉ D := fun h => hiD hc.2.2.2.1 h (hc.2.1 3).ne (hc.2.1 3)
  have hn7 : c 7 ∉ D := fun h => hiD hc.2.2.2.2 h (hc.2.1 6).ne (hc.2.1 6)
  have hTD : Disjoint T D := by
    apply Set.disjoint_left.mpr
    intro t ht htd
    rcases ht with rfl | rfl | rfl
    · exact hn1 htd
    · exact hn4 htd
    · exact hn7 htd
  have h14 : ¬ G.Adj (c 1) (c 4) := by
    intro h
    exact no_quadrilateral G hg (by simp [hc.1.eq_iff])
      (hc.2.1 1) (hc.2.1 2) (hc.2.1 3) h.symm
  have h47 : ¬ G.Adj (c 4) (c 7) := by
    intro h
    exact no_quadrilateral G hg (by simp [hc.1.eq_iff])
      (hc.2.1 4) (hc.2.1 5) (hc.2.1 6) h.symm
  have h71 : ¬ G.Adj (c 7) (c 1) := by
    intro h
    exact no_quadrilateral G hg (by simp [hc.1.eq_iff])
      (hc.2.1 7) (hc.2.1 8) (hc.2.1 0) h.symm
  have hiT : G.IsIndepSet T := by
    intro x hx y hy _ hxy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact hxy.ne rfl | exact h14 hxy | exact h14 hxy.symm |
      exact h47 hxy | exact h47 hxy.symm | exact h71 hxy | exact h71 hxy.symm
  have hno : ∀ t ∈ T, ∀ d ∈ D \ R, ¬ G.Adj t d := by
    intro t ht d hd htd
    rcases ht with rfl | rfl | rfl
    · exact retained_block_outside_cycle G hD hc hd (Or.inr htd.symm) 1 rfl
    · exact retained_block_outside_cycle G hD hc hd (Or.inr htd.symm) 4 rfl
    · exact retained_block_outside_cycle G hD hc hd (Or.inr htd.symm) 7 rfl
  have hN0 := degree_two_neighbors G h0 (hc.1.ne (by decide))
    (hc.2.1 0) (hc.2.1 8).symm
  have hN3 := degree_two_neighbors G h3 (hc.1.ne (by decide))
    (hc.2.1 2).symm (hc.2.1 3)
  have hN6 := degree_two_neighbors G h6 (hc.1.ne (by decide))
    (hc.2.1 5).symm (hc.2.1 6)
  have hcover : ∀ d ∈ R, ∀ x, ClosedAdjacent G d x → ∃ t ∈ T, ClosedAdjacent G t x := by
    intro d hd x hdx
    rcases hd with rfl | rfl | rfl
    · rcases hdx with rfl | hdx
      · exact ⟨c 1, by simp [T], Or.inr (hc.2.1 0).symm⟩
      · rcases (hN0 x).mp hdx with rfl | rfl
        · exact ⟨c 1, by simp [T], Or.inl rfl⟩
        · exact ⟨c 7, by simp [T], Or.inr (hc.2.1 7)⟩
    · rcases hdx with rfl | hdx
      · exact ⟨c 4, by simp [T], Or.inr (hc.2.1 3).symm⟩
      · rcases (hN3 x).mp hdx with rfl | rfl
        · exact ⟨c 1, by simp [T], Or.inr (hc.2.1 1)⟩
        · exact ⟨c 4, by simp [T], Or.inl rfl⟩
    · rcases hdx with rfl | hdx
      · exact ⟨c 7, by simp [T], Or.inr (hc.2.1 6).symm⟩
      · rcases (hN6 x).mp hdx with rfl | rfl
        · exact ⟨c 4, by simp [T], Or.inr (hc.2.1 4)⟩
        · exact ⟨c 7, by simp [T], Or.inl rfl⟩
  have hcard : T.ncard = R.ncard := by
    simp [T, R, Set.ncard_insert_of_notMem, hc.1.eq_iff]
  obtain ⟨_, hsum⟩ := efficient_replacement G hw hdeg hg hD hR hTD hiT hno hcover hcard
  simp only [R, T, Set.toFinset_insert, Set.toFinset_singleton] at hsum
  simp [hc.1.eq_iff, h0, h3, h6] at hsum
  have h1 := hdeg (c 1)
  have h4 := hdeg (c 4)
  have h7 := hdeg (c 7)
  omega

/-- Step 2: three degree-two centers force the whole graph to be a nine-cycle. -/
lemma step2_three_low [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hw : WellVeCovered G)
    (hdeg : ∀ v, 2 ≤ G.degree v) (hg : 8 ≤ G.girth)
    {D : Set V} (hD : IsEfficientDominating G D)
    {c : Fin 9 → V} (hcycle : IsAlignedNineCycle G D c)
    (h0 : G.degree (c 0) = 2) (h3 : G.degree (c 3) = 2)
    (h6 : G.degree (c 6) = 2) : G.girth = 9 := by
  obtain ⟨h1, h4, h7⟩ := three_low_shift G hw hdeg hg hD hcycle h0 h3 h6
  obtain ⟨h8, h5, h2⟩ := three_low_shift G hw hdeg hg hD (aligned_reverse G hcycle) h0 h6 h3
  apply aligned_degree_two_girth G hconn hcycle
  intro i
  fin_cases i <;> assumption

/-- A nine-cycle through three distinct centers, with each non-center adjacent to the right
center, is aligned. -/
lemma step3_aligned_of_blocks (G : SimpleGraph V) {D : Set V} (hD : IsEfficientDominating G D)
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 : V}
    (h0 : c0 ∈ D) (h3 : c3 ∈ D) (h6 : c6 ∈ D)
    (h03 : c0 ≠ c3) (h06 : c0 ≠ c6) (h36 : c3 ≠ c6)
    (h18 : c1 ≠ c8) (h24 : c2 ≠ c4) (h57 : c5 ≠ c7)
    (a01 : G.Adj c0 c1) (a12 : G.Adj c1 c2) (a23 : G.Adj c2 c3) (a34 : G.Adj c3 c4)
    (a45 : G.Adj c4 c5) (a56 : G.Adj c5 c6) (a67 : G.Adj c6 c7) (a78 : G.Adj c7 c8)
    (a80 : G.Adj c8 c0) :
    IsAlignedNineCycle G D ![c0, c1, c2, c3, c4, c5, c6, c7, c8] := by
  have k0 : ClosedAdjacent G c0 c0 := Or.inl rfl
  have k1 : ClosedAdjacent G c0 c1 := Or.inr a01
  have k8 : ClosedAdjacent G c0 c8 := Or.inr a80.symm
  have k2 : ClosedAdjacent G c3 c2 := Or.inr a23.symm
  have k3 : ClosedAdjacent G c3 c3 := Or.inl rfl
  have k4 : ClosedAdjacent G c3 c4 := Or.inr a34
  have k5 : ClosedAdjacent G c6 c5 := Or.inr a56.symm
  have k6 : ClosedAdjacent G c6 c6 := Or.inl rfl
  have k7 : ClosedAdjacent G c6 c7 := Or.inr a67
  have B03 : ∀ {x y : V}, ClosedAdjacent G c0 x → ClosedAdjacent G c3 y → x ≠ y :=
    fun hx hy => efficient_blocks_disjoint G hD h0 h3 h03 hx hy
  have B06 : ∀ {x y : V}, ClosedAdjacent G c0 x → ClosedAdjacent G c6 y → x ≠ y :=
    fun hx hy => efficient_blocks_disjoint G hD h0 h6 h06 hx hy
  have B36 : ∀ {x y : V}, ClosedAdjacent G c3 x → ClosedAdjacent G c6 y → x ≠ y :=
    fun hx hy => efficient_blocks_disjoint G hD h3 h6 h36 hx hy
  have n01 : c0 ≠ c1 := a01.ne
  have n02 : c0 ≠ c2 := B03 k0 k2
  have n03 : c0 ≠ c3 := B03 k0 k3
  have n04 : c0 ≠ c4 := B03 k0 k4
  have n05 : c0 ≠ c5 := B06 k0 k5
  have n06 : c0 ≠ c6 := B06 k0 k6
  have n07 : c0 ≠ c7 := B06 k0 k7
  have n08 : c0 ≠ c8 := a80.ne.symm
  have n12 : c1 ≠ c2 := a12.ne
  have n13 : c1 ≠ c3 := B03 k1 k3
  have n14 : c1 ≠ c4 := B03 k1 k4
  have n15 : c1 ≠ c5 := B06 k1 k5
  have n16 : c1 ≠ c6 := B06 k1 k6
  have n17 : c1 ≠ c7 := B06 k1 k7
  have n23 : c2 ≠ c3 := a23.ne
  have n25 : c2 ≠ c5 := B36 k2 k5
  have n26 : c2 ≠ c6 := B36 k2 k6
  have n27 : c2 ≠ c7 := B36 k2 k7
  have n28 : c2 ≠ c8 := (B03 k8 k2).symm
  have n34 : c3 ≠ c4 := a34.ne
  have n35 : c3 ≠ c5 := B36 k3 k5
  have n36 : c3 ≠ c6 := B36 k3 k6
  have n37 : c3 ≠ c7 := B36 k3 k7
  have n38 : c3 ≠ c8 := (B03 k8 k3).symm
  have n45 : c4 ≠ c5 := a45.ne
  have n46 : c4 ≠ c6 := B36 k4 k6
  have n47 : c4 ≠ c7 := B36 k4 k7
  have n48 : c4 ≠ c8 := (B03 k8 k4).symm
  have n56 : c5 ≠ c6 := a56.ne
  have n58 : c5 ≠ c8 := (B06 k8 k5).symm
  have n67 : c6 ≠ c7 := a67.ne
  have n68 : c6 ≠ c8 := (B06 k8 k6).symm
  have n78 : c7 ≠ c8 := a78.ne
  have hn : [c0, c1, c2, c3, c4, c5, c6, c7, c8].Nodup := by
    simp [n01, n02, n03, n04, n05, n06, n07, n08, n12, n13, n14, n15, n16, n17, h18,
      n23, h24, n25, n26, n27, n28, n34, n35, n36, n37, n38, n45, n46, n47, n48,
      n56, h57, n58, n67, n68, n78]
  refine ⟨?_, ?_, h0, h3, h6⟩
  · apply List.nodup_ofFn.mp
    simpa [List.ofFn_succ] using hn
  · intro i
    fin_cases i
    · exact a01
    · exact a12
    · exact a23
    · exact a34
    · exact a45
    · exact a56
    · exact a67
    · exact a78
    · exact a80

/-- For a cycle with two low centers (and girth not nine), every extra neighbor `t` of the
third center has a degree-two blocker of pattern `(c 1, t)`. -/
lemma step3_claimA [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hw : WellVeCovered G)
    (hdeg : ∀ v, 2 ≤ G.degree v) (hg : 8 ≤ G.girth) (hn9 : G.girth ≠ 9)
    {D : Set V} (hD : IsEfficientDominating G D)
    {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    (h0 : G.degree (c 0) = 2) (h3 : G.degree (c 3) = 2)
    {t : V} (ht : G.Adj (c 6) t) (ht5 : t ≠ c 5) (ht7 : t ≠ c 7) :
    ∃ h u v : V, h ∈ D ∧ G.degree h = 2 ∧ u ≠ v ∧ G.Adj h u ∧ G.Adj h v ∧
      (∀ z, G.Adj h z → z = u ∨ z = v) ∧ G.Adj (c 1) u ∧ G.Adj v t ∧
      h ≠ c 0 ∧ h ≠ c 6 := by
  obtain ⟨-, -, -, -, -, -, -, hBcard, hB⟩ := step1_exchange G hw hdeg hg hD hc ht ht5 ht7
  obtain ⟨h, hh⟩ := Set.nonempty_of_ncard_ne_zero
    (by omega : (ExchangeBlocked G D c t).ncard ≠ 0)
  obtain ⟨hhdeg, u, v, huv, hN, hpat⟩ := hB h hh
  have hhu : G.Adj h u := by
    change u ∈ G.neighborSet h
    rw [hN]
    simp
  have hhv : G.Adj h v := by
    change v ∈ G.neighborSet h
    rw [hN]
    simp
  have hN' : ∀ z, G.Adj h z → z = u ∨ z = v := by
    intro z hz
    have hz' : z ∈ G.neighborSet h := hz
    rw [hN] at hz'
    simpa using hz'
  have hret : h ∈ ExchangeRetained D c := hh.1
  have hhD : h ∈ D := hret.1
  have hh0 : h ≠ c 0 := fun e => hret.2 (by simp [e])
  have hh3 : h ≠ c 3 := fun e => hret.2 (by simp [e])
  have hh6 : h ≠ c 6 := fun e => hret.2 (by simp [e])
  rcases hpat with ⟨hau, htv⟩ | ⟨hbu, hpv⟩
  · exact ⟨h, u, v, hhD, hhdeg, huv, hhu, hhv, hN', hau, htv.symm, hh0, hh6⟩
  · exfalso
    have hc' := step3_aligned_of_blocks G hD (c0 := c 0) (c1 := c 1) (c2 := c 2) (c3 := c 3)
      (c4 := c 4) (c5 := v) (c6 := h) (c7 := u) (c8 := c 8)
      hc.2.2.1 hc.2.2.2.1 hhD
      (hc.1.ne (by decide)) (Ne.symm hh0) (Ne.symm hh3) (hc.1.ne (by decide))
      (hc.1.ne (by decide)) huv.symm (hc.2.1 0) (hc.2.1 1) (hc.2.1 2) (hc.2.1 3)
      hpv hhv.symm hhu hbu.symm (hc.2.1 8)
    exact hn9 (step2_three_low G hconn hw hdeg hg hD hc' h0 h3 hhdeg)

/-- The big swap of the two-low lemma: replacing `c 0`, `c 6` and the blockers `h_t` by
`c 1`, `c 7` and the `v_t` forces `deg (c 7) = 2`. -/
lemma step3_swap [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hw : WellVeCovered G) (hdeg : ∀ v, 2 ≤ G.degree v) (hg : 8 ≤ G.girth)
    {D : Set V} (hD : IsEfficientDominating G D)
    {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c) (h0 : G.degree (c 0) = 2)
    (F : Finset V) (hFm : ∀ t, t ∈ F ↔ G.Adj (c 6) t ∧ t ≠ c 7)
    (hf uf vf : V → V)
    (hs : ∀ t ∈ F, hf t ∈ D ∧ G.degree (hf t) = 2 ∧ uf t ≠ vf t ∧ G.Adj (hf t) (uf t) ∧
      G.Adj (hf t) (vf t) ∧ (∀ z, G.Adj (hf t) z → z = uf t ∨ z = vf t) ∧
      G.Adj (c 1) (uf t) ∧ G.Adj (vf t) t ∧ hf t ≠ c 0 ∧ hf t ≠ c 6) :
    G.degree (c 7) = 2 := by
  classical
  have hiD := efficient_independent G hD
  have uniq : ∀ z k₁ k₂, k₁ ∈ D → k₂ ∈ D → ClosedAdjacent G k₁ z →
      ClosedAdjacent G k₂ z → k₁ = k₂ :=
    fun z _ _ h₁ h₂ a₁ a₂ => (hD z).unique ⟨h₁, a₁⟩ ⟨h₂, a₂⟩
  have c0D := hc.2.2.1
  have c6D := hc.2.2.2.2
  have sD : ∀ t ∈ F, hf t ∈ D := fun t ht => (hs t ht).1
  have s2 : ∀ t ∈ F, G.degree (hf t) = 2 := fun t ht => (hs t ht).2.1
  have suv : ∀ t ∈ F, uf t ≠ vf t := fun t ht => (hs t ht).2.2.1
  have shu : ∀ t ∈ F, G.Adj (hf t) (uf t) := fun t ht => (hs t ht).2.2.2.1
  have shv : ∀ t ∈ F, G.Adj (hf t) (vf t) := fun t ht => (hs t ht).2.2.2.2.1
  have sN : ∀ t ∈ F, ∀ z, G.Adj (hf t) z → z = uf t ∨ z = vf t :=
    fun t ht => (hs t ht).2.2.2.2.2.1
  have sau : ∀ t ∈ F, G.Adj (c 1) (uf t) := fun t ht => (hs t ht).2.2.2.2.2.2.1
  have svt : ∀ t ∈ F, G.Adj (vf t) t := fun t ht => (hs t ht).2.2.2.2.2.2.2.1
  have sh0 : ∀ t ∈ F, hf t ≠ c 0 := fun t ht => (hs t ht).2.2.2.2.2.2.2.2.1
  have sh6 : ∀ t ∈ F, hf t ≠ c 6 := fun t ht => (hs t ht).2.2.2.2.2.2.2.2.2
  have hF6 : ∀ t ∈ F, G.Adj (c 6) t := fun t ht => ((hFm t).mp ht).1
  have hF7 : ∀ t ∈ F, t ≠ c 7 := fun t ht => ((hFm t).mp ht).2
  -- distinctness facts
  have v6 : ∀ t ∈ F, vf t ≠ c 6 := by
    intro t ht e
    have h := shv t ht
    rw [e] at h
    exact hiD (sD t ht) c6D h.ne h
  have vs : ∀ s ∈ F, ∀ t ∈ F, vf t ≠ s := by
    intro s hs' t ht e
    have h := shv t ht
    rw [e] at h
    exact sh6 t ht (uniq s _ _ (sD t ht) c6D (Or.inr h) (Or.inr (hF6 s hs')))
  have v1 : ∀ t ∈ F, vf t ≠ c 1 := by
    intro t ht e
    have h := shv t ht
    rw [e] at h
    exact sh0 t ht (uniq (c 1) _ _ (sD t ht) c0D (Or.inr h) (Or.inr (hc.2.1 0)))
  have v7 : ∀ t ∈ F, vf t ≠ c 7 := by
    intro t ht e
    have h := shv t ht
    rw [e] at h
    exact sh6 t ht (uniq (c 7) _ _ (sD t ht) c6D (Or.inr h) (Or.inr (hc.2.1 6)))
  have vD : ∀ t ∈ F, vf t ∉ D := fun t ht hv => hiD (sD t ht) hv (shv t ht).ne (shv t ht)
  have h1 : ∀ t ∈ F, hf t ≠ c 1 := by
    intro t ht e
    have h := sD t ht
    rw [e] at h
    exact hiD c0D h (hc.2.1 0).ne (hc.2.1 0)
  have u0 : ∀ t ∈ F, uf t ≠ c 0 := by
    intro t ht e
    have h := shu t ht
    rw [e] at h
    exact hiD (sD t ht) c0D h.ne h
  have c1D : c 1 ∉ D := fun h => hiD c0D h (hc.2.1 0).ne (hc.2.1 0)
  have c7D : c 7 ∉ D := fun h => hiD c6D h (hc.2.1 6).ne (hc.2.1 6)
  -- `c 1` is not adjacent to any `v_t`
  have N1v : ∀ t ∈ F, ¬ G.Adj (c 1) (vf t) := by
    intro t ht hadj
    exact no_quadrilateral G hg (a := c 1) (b := uf t) (c := hf t) (d := vf t)
      (by simp [(shu t ht).ne.symm, suv t ht, (sau t ht).ne.symm, (shv t ht).ne, h1 t ht,
        v1 t ht])
      (sau t ht) (shu t ht).symm (shv t ht) hadj.symm
  have Fv_inj : ∀ s ∈ F, ∀ t ∈ F, vf s = vf t → s = t := by
    intro s hs' t ht e
    by_contra hst
    have hvt := svt t ht
    rw [← e] at hvt
    exact no_quadrilateral G hg (a := c 6) (b := s) (c := vf s) (d := t)
      (by simp [(svt s hs').ne.symm, hst, (hF6 s hs').ne.symm, vs t ht s hs', v6 s hs',
        (hF6 t ht).ne.symm])
      (hF6 s hs') (svt s hs').symm hvt (hF6 t ht).symm
  have Fh_inj : ∀ s ∈ F, ∀ t ∈ F, hf s = hf t → s = t := by
    intro s hs' t ht e
    have hv : G.Adj (hf s) (vf t) := e ▸ shv t ht
    rcases sN s hs' (vf t) hv with h | h
    · exact absurd (h ▸ sau s hs') (N1v t ht)
    · exact Fv_inj s hs' t ht h.symm
  have Fu_inj : ∀ s ∈ F, ∀ t ∈ F, uf s = uf t → s = t := by
    intro s hs' t ht e
    apply Fh_inj s hs' t ht
    have h := shu t ht
    rw [← e] at h
    exact uniq (uf s) _ _ (sD s hs') (sD t ht) (Or.inr (shu s hs')) (Or.inr h)
  -- independence facts
  have N17 : ¬ G.Adj (c 1) (c 7) := by
    intro hadj
    exact no_quadrilateral G hg (a := c 1) (b := c 0) (c := c 8) (d := c 7)
      (by simp [hc.1.eq_iff]) (hc.2.1 0).symm (hc.2.1 8).symm (hc.2.1 7).symm hadj.symm
  have N7v : ∀ t ∈ F, ¬ G.Adj (c 7) (vf t) := by
    intro t ht hadj
    exact no_quadrilateral G hg (a := c 7) (b := c 6) (c := t) (d := vf t)
      (by simp [hc.1.eq_iff, (hF6 t ht).ne, (v6 t ht).symm, (svt t ht).ne.symm, hF7 t ht,
        v7 t ht])
      (hc.2.1 6).symm (hF6 t ht) (svt t ht).symm hadj.symm
  have Nvv : ∀ s ∈ F, ∀ t ∈ F, ¬ G.Adj (vf s) (vf t) := by
    intro s hs' t ht hadj
    have hst : s ≠ t := by
      rintro rfl
      exact hadj.ne rfl
    exact no_pentagon G hg (a := c 6) (b := s) (c := vf s) (d := vf t) (e := t)
      (by simp [(svt s hs').ne.symm, (vs s hs' t ht).symm, hst, (hF6 s hs').ne.symm,
        hadj.ne, vs t ht s hs', v6 s hs', (svt t ht).ne, v6 t ht, (hF6 t ht).ne.symm])
      (hF6 s hs') (svt s hs').symm hadj (svt t ht) (hF6 t ht).symm
  -- the replacement sets
  have hHinj : Set.InjOn hf ↑F := by
    intro s hs' t ht e
    exact Fh_inj s hs' t ht e
  have hVinj : Set.InjOn vf ↑F := by
    intro s hs' t ht e
    exact Fv_inj s hs' t ht e
  have hUinj : Set.InjOn uf ↑F := by
    intro s hs' t ht e
    exact Fu_inj s hs' t ht e
  have hcH : (F.image hf).card = F.card := Finset.card_image_of_injOn hHinj
  have hcV : (F.image vf).card = F.card := Finset.card_image_of_injOn hVinj
  have hcU : (F.image uf).card = F.card := Finset.card_image_of_injOn hUinj
  obtain ⟨R, hRd⟩ : ∃ R : Finset V, R = insert (c 0) (insert (c 6) (F.image hf)) := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T : Finset V, T = insert (c 1) (insert (c 7) (F.image vf)) := ⟨_, rfl⟩
  have memR : ∀ z, z ∈ (R : Set V) ↔ z = c 0 ∨ z = c 6 ∨ ∃ t ∈ F, hf t = z := by
    intro z
    simp [hRd]
  have memT : ∀ z, z ∈ (T : Set V) ↔ z = c 1 ∨ z = c 7 ∨ ∃ t ∈ F, vf t = z := by
    intro z
    simp [hTd]
  have hR : (R : Set V) ⊆ D := by
    intro z hz
    rcases (memR z).mp hz with rfl | rfl | ⟨t, ht, rfl⟩
    · exact c0D
    · exact c6D
    · exact sD t ht
  have hTD : Disjoint (T : Set V) D := by
    rw [Set.disjoint_left]
    intro z hz hzD
    rcases (memT z).mp hz with rfl | rfl | ⟨t, ht, rfl⟩
    · exact c1D hzD
    · exact c7D hzD
    · exact vD t ht hzD
  have hiT : G.IsIndepSet (T : Set V) := by
    intro x hx y hy _ hxy
    rcases (memT x).mp hx with rfl | rfl | ⟨s, hs', rfl⟩ <;>
      rcases (memT y).mp hy with rfl | rfl | ⟨t, ht, rfl⟩
    · exact hxy.ne rfl
    · exact N17 hxy
    · exact N1v t ht hxy
    · exact N17 hxy.symm
    · exact hxy.ne rfl
    · exact N7v t ht hxy
    · exact N1v s hs' hxy.symm
    · exact N7v s hs' hxy.symm
    · exact Nvv s hs' t ht hxy
  have hno : ∀ z ∈ (T : Set V), ∀ k ∈ D \ (R : Set V), ¬ G.Adj z k := by
    intro z hz k hk hadj
    apply hk.2
    rcases (memT z).mp hz with rfl | rfl | ⟨t, ht, rfl⟩
    · rw [uniq _ _ _ hk.1 c0D (Or.inr hadj.symm) (Or.inr (hc.2.1 0))]
      exact (memR _).mpr (Or.inl rfl)
    · rw [uniq _ _ _ hk.1 c6D (Or.inr hadj.symm) (Or.inr (hc.2.1 6))]
      exact (memR _).mpr (Or.inr (Or.inl rfl))
    · rw [uniq _ _ _ hk.1 (sD t ht) (Or.inr hadj.symm) (Or.inr (shv t ht))]
      exact (memR _).mpr (Or.inr (Or.inr ⟨t, ht, rfl⟩))
  have hN0 := degree_two_neighbors G h0 (hc.1.ne (by decide : (1 : Fin 9) ≠ 8))
    (hc.2.1 0) (hc.2.1 8).symm
  have hcover : ∀ d ∈ (R : Set V), ∀ x, ClosedAdjacent G d x →
      ∃ w ∈ (T : Set V), ClosedAdjacent G w x := by
    intro d hd x hdx
    rcases (memR d).mp hd with rfl | rfl | ⟨t, ht, rfl⟩
    · rcases hdx with rfl | hdx
      · exact ⟨c 1, (memT _).mpr (Or.inl rfl), Or.inr (hc.2.1 0).symm⟩
      · rcases (hN0 x).mp hdx with rfl | rfl
        · exact ⟨c 1, (memT _).mpr (Or.inl rfl), Or.inl rfl⟩
        · exact ⟨c 7, (memT _).mpr (Or.inr (Or.inl rfl)), Or.inr (hc.2.1 7)⟩
    · rcases hdx with rfl | hdx
      · exact ⟨c 7, (memT _).mpr (Or.inr (Or.inl rfl)), Or.inr (hc.2.1 6).symm⟩
      · by_cases hx7 : x = c 7
        · exact ⟨c 7, (memT _).mpr (Or.inr (Or.inl rfl)), Or.inl hx7.symm⟩
        · have hxF : x ∈ F := (hFm x).mpr ⟨hdx, hx7⟩
          exact ⟨vf x, (memT _).mpr (Or.inr (Or.inr ⟨x, hxF, rfl⟩)), Or.inr (svt x hxF)⟩
    · rcases hdx with rfl | hdx
      · exact ⟨vf t, (memT _).mpr (Or.inr (Or.inr ⟨t, ht, rfl⟩)), Or.inr (shv t ht).symm⟩
      · rcases sN t ht x hdx with rfl | rfl
        · exact ⟨c 1, (memT _).mpr (Or.inl rfl), Or.inr (sau t ht)⟩
        · exact ⟨vf t, (memT _).mpr (Or.inr (Or.inr ⟨t, ht, rfl⟩)), Or.inl rfl⟩
  have n7V : c 7 ∉ F.image vf := by
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun t ht => v7 t ht
  have n1 : c 1 ∉ insert (c 7) (F.image vf) := by
    simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨hc.1.ne (by decide), fun t ht => v1 t ht⟩
  have n6H : c 6 ∉ F.image hf := by
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun t ht => sh6 t ht
  have n0 : c 0 ∉ insert (c 6) (F.image hf) := by
    simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨hc.1.ne (by decide), fun t ht => sh0 t ht⟩
  have hcard : (T : Set V).ncard = (R : Set V).ncard := by
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset, hTd, hRd,
      Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n7V,
      Finset.card_insert_of_notMem n0, Finset.card_insert_of_notMem n6H, hcH, hcV]
  obtain ⟨-, hsum⟩ := efficient_replacement G hw hdeg hg hD hR hTD hiT hno hcover hcard
  simp only [Finset.toFinset_coe] at hsum
  rw [hRd, hTd, Finset.sum_insert n0, Finset.sum_insert n6H, Finset.sum_insert n1,
    Finset.sum_insert n7V, Finset.sum_image hHinj, Finset.sum_image hVinj] at hsum
  have hHsum : ∑ x ∈ F, G.degree (hf x) = 2 * F.card := by
    rw [Finset.sum_congr rfl (fun t ht => s2 t ht), Finset.sum_const, smul_eq_mul, mul_comm]
  have hVsum : 2 * F.card ≤ ∑ x ∈ F, G.degree (vf x) := by
    calc 2 * F.card = ∑ _x ∈ F, 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ F, G.degree (vf x) := Finset.sum_le_sum (fun t _ => hdeg (vf t))
  have hdeg1 : F.card + 1 ≤ G.degree (c 1) := by
    have hsub : insert (c 0) (F.image uf) ⊆ G.neighborFinset (c 1) := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_image] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | ⟨t, ht, rfl⟩
      · exact (hc.2.1 0).symm
      · exact sau t ht
    have h0U : c 0 ∉ F.image uf := by
      simp only [Finset.mem_image, not_exists, not_and]
      exact fun t ht => u0 t ht
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem h0U, hcU,
      SimpleGraph.card_neighborFinset_eq_degree] at hle
    exact hle
  have hdeg6 : G.degree (c 6) = F.card + 1 := by
    have hNF : G.neighborFinset (c 6) = insert (c 7) F := by
      ext z
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hFm]
      constructor
      · intro h
        by_cases hz : z = c 7
        · exact Or.inl hz
        · exact Or.inr ⟨h, hz⟩
      · rintro (rfl | ⟨h, -⟩)
        · exact hc.2.1 6
        · exact h
    have h7F : c 7 ∉ F := fun h => ((hFm _).mp h).2 rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNF, Finset.card_insert_of_notMem h7F]
  have h7 := hdeg (c 7)
  omega

/-- The established conclusion of the two-low lemma, for any aligned cycle with
`deg (c 0) = deg (c 3) = 2` when the girth is not nine. -/
lemma step3_core [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hw : WellVeCovered G)
    (hdeg : ∀ v, 2 ≤ G.degree v) (hg : 8 ≤ G.girth) (hn9 : G.girth ≠ 9)
    {D : Set V} (hD : IsEfficientDominating G D)
    {c : Fin 9 → V} (hc : IsAlignedNineCycle G D c)
    (h0 : G.degree (c 0) = 2) (h3 : G.degree (c 3) = 2) :
    G.degree (c 7) = 2 ∧ ∀ t, G.Adj (c 6) t → t ≠ c 5 → t ≠ c 7 →
      ∃ h u v : V, h ∈ D ∧ G.degree h = 2 ∧ u ≠ v ∧ G.Adj h u ∧ G.Adj h v ∧
        (∀ z, G.Adj h z → z = u ∨ z = v) ∧ G.Adj (c 1) u ∧ G.Adj v t ∧
        h ≠ c 0 ∧ h ≠ c 6 := by
  classical
  refine ⟨?_, fun t ht ht5 ht7 => step3_claimA G hconn hw hdeg hg hn9 hD hc h0 h3 ht ht5 ht7⟩
  obtain ⟨F, hFd⟩ : ∃ F : Finset V, F = (G.neighborFinset (c 6)).erase (c 7) := ⟨_, rfl⟩
  have hFm : ∀ t, t ∈ F ↔ G.Adj (c 6) t ∧ t ≠ c 7 := by
    intro t
    rw [hFd, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact and_comm
  have hN3 := degree_two_neighbors G h3 (hc.1.ne (by decide : (2 : Fin 9) ≠ 4))
    (hc.2.1 2).symm (hc.2.1 3)
  have hex : ∀ t, ∃ h u v : V, t ∈ F → (h ∈ D ∧ G.degree h = 2 ∧ u ≠ v ∧ G.Adj h u ∧
      G.Adj h v ∧ (∀ z, G.Adj h z → z = u ∨ z = v) ∧ G.Adj (c 1) u ∧ G.Adj v t ∧
      h ≠ c 0 ∧ h ≠ c 6) := by
    intro t
    by_cases htF : t ∈ F
    · obtain ⟨ht, ht7⟩ := (hFm t).mp htF
      by_cases ht5 : t = c 5
      · subst ht5
        exact ⟨c 3, c 2, c 4, fun _ => ⟨hc.2.2.2.1, h3, hc.1.ne (by decide), (hc.2.1 2).symm,
          hc.2.1 3, fun z hz => (hN3 z).mp hz, hc.2.1 1, hc.2.1 4, hc.1.ne (by decide),
          hc.1.ne (by decide)⟩⟩
      · obtain ⟨h, u, v, hp⟩ := step3_claimA G hconn hw hdeg hg hn9 hD hc h0 h3 ht ht5 ht7
        exact ⟨h, u, v, fun _ => hp⟩
    · exact ⟨t, t, t, fun h => absurd h htF⟩
  choose hf uf vf hspec using hex
  exact step3_swap G hw hdeg hg hD hc h0 F hFm hf uf vf hspec

/-- Step 3: the two-low-center exchange and its reverse. -/
lemma step3_two_low [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hw : WellVeCovered G)
    (hdeg : ∀ v, 2 ≤ G.degree v) (hg : 8 ≤ G.girth)
    {D : Set V} (hD : IsEfficientDominating G D)
    {c : Fin 9 → V} (hcycle : IsAlignedNineCycle G D c)
    (h0 : G.degree (c 0) = 2) (h3 : G.degree (c 3) = 2) : G.girth = 9 := by
  classical
  by_contra hn9
  have h6 : G.degree (c 6) ≠ 2 := fun h6 =>
    hn9 (step2_three_low G hconn hw hdeg hg hD hcycle h0 h3 h6)
  have h6gt : 2 < G.degree (c 6) := by have := hdeg (c 6); omega
  have hlt : ({c 5, c 7} : Finset V).card < (G.neighborFinset (c 6)).card := by
    have hpair : ({c 5, c 7} : Finset V).card ≤ 2 := by
      simpa using Finset.card_insert_le (c 5) ({c 7} : Finset V)
    rw [G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨t, ht, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have ht' : G.Adj (c 6) t := (G.mem_neighborFinset (c 6) t).mp ht
  have ht5 : t ≠ c 5 := fun heq => hout (by simp [heq])
  have ht7 : t ≠ c 7 := fun heq => hout (by simp [heq])
  obtain ⟨-, hA⟩ := step3_core G hconn hw hdeg hg hn9 hD hcycle h0 h3
  obtain ⟨h, u, v, hhD, hhdeg, huv, hhu, hhv, hN, hau, hvt, hh0, hh6⟩ := hA t ht' ht5 ht7
  -- the cycle `h u a d b y f t v`
  have hc2 := step3_aligned_of_blocks G hD (c0 := h) (c1 := u) (c2 := c 1) (c3 := c 0)
    (c4 := c 8) (c5 := c 7) (c6 := c 6) (c7 := t) (c8 := v) hhD hcycle.2.2.1 hcycle.2.2.2.2
    hh0 hh6 (hcycle.1.ne (by decide)) huv (hcycle.1.ne (by decide)) (Ne.symm ht7)
    hhu hau.symm (hcycle.2.1 0).symm (hcycle.2.1 8).symm (hcycle.2.1 7).symm
    (hcycle.2.1 6).symm ht' hvt.symm hhv.symm
  obtain ⟨htdeg, -⟩ := step3_core G hconn hw hdeg hg hn9 hD hc2 hhdeg h0
  have htdeg' : G.degree t = 2 := htdeg
  -- the reversed cycle `e x a d b y f q p`
  have hc3 := step3_aligned_of_blocks G hD (c0 := c 3) (c1 := c 2) (c2 := c 1) (c3 := c 0)
    (c4 := c 8) (c5 := c 7) (c6 := c 6) (c7 := c 5) (c8 := c 4) hcycle.2.2.2.1 hcycle.2.2.1
    hcycle.2.2.2.2 (hcycle.1.ne (by decide)) (hcycle.1.ne (by decide))
    (hcycle.1.ne (by decide)) (hcycle.1.ne (by decide)) (hcycle.1.ne (by decide))
    (hcycle.1.ne (by decide))
    (hcycle.2.1 2).symm (hcycle.2.1 1).symm (hcycle.2.1 0).symm (hcycle.2.1 8).symm
    (hcycle.2.1 7).symm (hcycle.2.1 6).symm (hcycle.2.1 5).symm (hcycle.2.1 4).symm
    (hcycle.2.1 3).symm
  obtain ⟨-, hA'⟩ := step3_core G hconn hw hdeg hg hn9 hD hc3 h3 h0
  obtain ⟨h', u', v', hh'D, -, hu'v', hh'u', hh'v', -, hxu', hv't, -, -⟩ :=
    hA' t ht' ht7 ht5
  have hiD := efficient_independent G hD
  have hv6 : c 6 ≠ v := by
    intro e
    rw [← e] at hhv
    exact hiD hhD hcycle.2.2.2.2 hhv.ne hhv
  have hNt := degree_two_neighbors G htdeg' hv6 ht'.symm hvt.symm
  rcases (hNt v').mp hv't.symm with e | e
  · rw [e] at hh'v'
    exact hiD hh'D hcycle.2.2.2.2 hh'v'.ne hh'v'
  · have hh'v : G.Adj h' v := e ▸ hh'v'
    have hhh : h' = h := (hD v).unique ⟨hh'D, Or.inr hh'v⟩ ⟨hhD, Or.inr hhv⟩
    rw [hhh] at hh'u'
    rcases hN u' hh'u' with e' | e'
    · rw [e'] at hxu'
      exact no_triangle G hg (hcycle.2.1 1) hxu' hau.symm
    · exact hu'v' (e'.trans e.symm)

/-- The two blocker patterns both give an aligned cycle through the old low center
and the blocked center. -/
lemma blocker_cycle (G : SimpleGraph V) {D : Set V}
    (hD : IsEfficientDominating G D) {c : Fin 9 → V}
    (hc : IsAlignedNineCycle G D c) {t h u v : V}
    (ht : G.Adj (c 6) t) (ht5 : t ≠ c 5) (ht7 : t ≠ c 7)
    (hh : h ∈ ExchangeRetained D c) (huv : u ≠ v)
    (hhu : G.Adj h u) (hhv : G.Adj h v)
    (hpat : (G.Adj (c 1) u ∧ G.Adj t v) ∨
      (G.Adj (c 8) u ∧ G.Adj (c 4) v)) :
    ∃ c' : Fin 9 → V, IsAlignedNineCycle G D c' ∧ c' 0 = c 0 ∧ c' 3 = h := by
  have hhc := retained_block_outside_cycle G hD hc hh (Or.inl rfl)
  have huc := retained_block_outside_cycle G hD hc hh (Or.inr hhu)
  have hvc := retained_block_outside_cycle G hD hc hh (Or.inr hhv)
  have htc := extra_neighbor_outside_cycle G hD hc ht ht5 ht7
  have hh6 : h ≠ c 6 := by intro heq; exact hh.2 (by simp [heq])
  have hht : h ≠ t := efficient_blocks_disjoint G hD hh.1 hc.2.2.2.2 hh6
    (Or.inl rfl) (Or.inr ht)
  have hut : u ≠ t := efficient_blocks_disjoint G hD hh.1 hc.2.2.2.2 hh6
    (Or.inr hhu) (Or.inr ht)
  have hvt : v ≠ t := efficient_blocks_disjoint G hD hh.1 hc.2.2.2.2 hh6
    (Or.inr hhv) (Or.inr ht)
  rcases hpat with ⟨hau, htv⟩ | ⟨hbu, hpv⟩
  · let c' : Fin 9 → V := ![c 0, c 1, u, h, v, t, c 6, c 7, c 8]
    have hn : [c 0, c 1, u, h, v, t, c 6, c 7, c 8].Nodup := by
      simp [hc.1.eq_iff, hhc, huc, hvc, htc, Ne.symm (huc 0), Ne.symm (huc 1),
        Ne.symm (hhc 0), Ne.symm (hhc 1), Ne.symm (hvc 0), Ne.symm (hvc 1),
        Ne.symm (htc 0), Ne.symm (htc 1), hhu.ne.symm, hhv.ne, huv, hht, hut, hvt]
    refine ⟨c', ⟨?_, ?_, hc.2.2.1, hh.1, hc.2.2.2.2⟩, rfl, rfl⟩
    · apply List.nodup_ofFn.mp
      simpa [c', List.ofFn_succ] using hn
    · intro i
      fin_cases i
      · exact hc.2.1 0
      · exact hau
      · exact hhu.symm
      · exact hhv
      · exact htv.symm
      · exact ht.symm
      · exact hc.2.1 6
      · exact hc.2.1 7
      · exact hc.2.1 8
  · let c' : Fin 9 → V := ![c 0, c 8, u, h, v, c 4, c 3, c 2, c 1]
    have hn : [c 0, c 8, u, h, v, c 4, c 3, c 2, c 1].Nodup := by
      simp [hc.1.eq_iff, hhc, huc, hvc, Ne.symm (huc 0), Ne.symm (huc 8),
        Ne.symm (hhc 0), Ne.symm (hhc 8), Ne.symm (hvc 0), Ne.symm (hvc 8),
        hhu.ne.symm, hhv.ne, huv]
    refine ⟨c', ⟨?_, ?_, hc.2.2.1, hh.1, hc.2.2.2.1⟩, rfl, rfl⟩
    · apply List.nodup_ofFn.mp
      simpa [c', List.ofFn_succ] using hn
    · intro i
      fin_cases i
      · exact (hc.2.1 8).symm
      · exact hbu
      · exact hhu.symm
      · exact hhv
      · exact hpv.symm
      · exact (hc.2.1 3).symm
      · exact (hc.2.1 2).symm
      · exact (hc.2.1 1).symm
      · exact (hc.2.1 0).symm

/-- Step 4: either type of blocked center gives a cycle with two low centers. -/
lemma step4_one_low [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hw : WellVeCovered G)
    (hdeg : ∀ v, 2 ≤ G.degree v) (hg : 8 ≤ G.girth)
    {D : Set V} (hD : IsEfficientDominating G D)
    {c : Fin 9 → V} (hcycle : IsAlignedNineCycle G D c)
    (h0 : G.degree (c 0) = 2) : G.girth = 9 := by
  classical
  by_cases h6 : G.degree (c 6) = 2
  · exact step3_two_low G hconn hw hdeg hg hD (aligned_reverse G hcycle) h0 h6
  have h6gt : 2 < G.degree (c 6) := by have := hdeg (c 6); omega
  have hlt : ({c 5, c 7} : Finset V).card < (G.neighborFinset (c 6)).card := by
    have hpair : ({c 5, c 7} : Finset V).card ≤ 2 := by
      simpa using Finset.card_insert_le (c 5) ({c 7} : Finset V)
    rw [G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨t, ht, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have ht' : G.Adj (c 6) t := (G.mem_neighborFinset (c 6) t).mp ht
  have ht5 : t ≠ c 5 := fun heq => hout (by simp [heq])
  have ht7 : t ≠ c 7 := fun heq => hout (by simp [heq])
  obtain ⟨_, _, _, _, _, _, _, hBcard, hB⟩ :=
    step1_exchange G hw hdeg hg hD hcycle ht' ht5 ht7
  obtain ⟨h, hh⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
    (ExchangeBlocked G D c t).ncard ≠ 0)
  obtain ⟨hhdeg, u, v, huv, hN, hpat⟩ := hB h hh
  have hhu : G.Adj h u := by
    change u ∈ G.neighborSet h
    rw [hN]
    simp
  have hhv : G.Adj h v := by
    change v ∈ G.neighborSet h
    rw [hN]
    simp
  obtain ⟨c', hc', hc0, hc3⟩ := blocker_cycle G hD hcycle ht' ht5 ht7 hh.1 huv hhu hhv hpat
  apply step3_two_low G hconn hw hdeg hg hD hc'
  · exact (congrArg (fun v => G.degree v) hc0).trans h0
  · exact (congrArg (fun v => G.degree v) hc3).trans hhdeg

lemma step5_no_hexagon (G : SimpleGraph V) (hg : 8 ≤ G.girth) {a b c d e f : V}
    (hn : [b, c, d, e, f, a].Nodup)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfa : G.Adj f a) : False := by
  let w : G.Walk a a :=
    .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfa .nil)))))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      simpa [w] using hn
    · simp [w]
  have := G.girth_le_length hw
  simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

lemma step5_no_heptagon (G : SimpleGraph V) (hg : 8 ≤ G.girth) {a b c d e f g : V}
    (hn : [b, c, d, e, f, g, a].Nodup)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfg : G.Adj f g) (hga : G.Adj g a) : False := by
  let w : G.Walk a a :=
    .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfg (.cons hga .nil))))))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      simpa [w] using hn
    · simp [w]
  have := G.girth_le_length hw
  simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

/-- A vertex at distance `k + 1` from `r` has a neighbor at distance `k`. -/
lemma step5_parent (G : SimpleGraph V) (hconn : G.Connected) {r x : V} {k : ℕ}
    (hx : G.dist r x = k + 1) : ∃ p, G.Adj p x ∧ G.dist r p = k := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x r
  rw [SimpleGraph.dist_comm, hx] at hw
  cases w with
  | nil => simp at hw
  | @cons _ y _ h q =>
    refine ⟨y, h.symm, ?_⟩
    have h1 : G.dist y r ≤ q.length := SimpleGraph.dist_le q
    simp only [SimpleGraph.Walk.length_cons] at hw
    rw [SimpleGraph.dist_comm] at h1
    rcases h.diff_dist_adj (u := r) with h2 | h2 | h2 <;> omega

/-- Step 5: fourth-layer children of third-layer centers are independent. -/
lemma step5_layer_construction [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, 2 ≤ G.degree v) (hg : 8 ≤ G.girth)
    {D : Set V} (hD : IsEfficientDominating G D) {r : V}
    (hr : r ∈ D) (hrdeg : G.degree r = 2)
    (hno : ∀ c : Fin 9 → V, IsAlignedNineCycle G D c → c 0 = r → False) :
    ∃ P : Set V, P ⊆ Layer G r 4 ∧ G.IsIndepSet P ∧
      ∀ x ∈ Layer G r 3, ∃ p ∈ P, G.Adj x p := by
  classical
  have hr0 : G.dist r r = 0 := SimpleGraph.dist_self
  have hadj : ∀ u v, G.Adj u v → G.dist r v ≤ G.dist r u + 1 ∧
      G.dist r u ≤ G.dist r v + 1 := by
    intro u v huv
    rcases huv.diff_dist_adj (u := r) with h | h | h <;> omega
  have hpar : ∀ x k, G.dist r x = k + 1 → ∃ p, G.Adj p x ∧ G.dist r p = k :=
    fun x k hx => step5_parent G hconn hx
  have hL1 : ∀ v, G.dist r v = 1 → G.Adj r v :=
    fun v hv => SimpleGraph.dist_eq_one_iff_adj.mp hv
  have hiD := efficient_independent G hD
  -- no center lies in the second layer
  have hL2 : ∀ v, G.dist r v = 2 → v ∉ D := by
    intro v hv hvD
    obtain ⟨p, hpv, hp⟩ := hpar v 1 hv
    have := (hD p).unique ⟨hr, Or.inr (hL1 p hp)⟩ ⟨hvD, Or.inr hpv.symm⟩
    subst this
    omega
  -- no edges inside the third layer
  have hnoL3 : ∀ u v, G.dist r u = 3 → G.dist r v = 3 → G.Adj u v → False := by
    intro u v hu hv huv
    have huv' : ¬ u = v := huv.ne
    obtain ⟨p, hpu, hp⟩ := hpar u 2 hu
    obtain ⟨p', hpv, hp'⟩ := hpar v 2 hv
    by_cases hpp : p = p'
    · subst hpp
      exact no_triangle G hg hpu huv hpv.symm
    obtain ⟨q, hqp, hq⟩ := hpar p 1 hp
    obtain ⟨q', hqp', hq'⟩ := hpar p' 1 hp'
    by_cases hqq : q = q'
    · subst hqq
      refine no_pentagon G hg ?_ hqp hpu huv hpv.symm hqp'.symm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
        or_false, and_true, not_false_eq_true]
      and_intros <;> intro h <;>
        first
        | (have := congrArg (G.dist r) h; omega)
        | exact absurd h ‹_›
    · refine step5_no_heptagon G hg ?_ (hL1 q hq) hqp hpu huv hpv.symm hqp'.symm
        (hL1 q' hq').symm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
        or_false, and_true, not_false_eq_true]
      and_intros <;> intro h <;>
        first
        | (have := congrArg (G.dist r) h; omega)
        | exact absurd h ‹_›
  -- a third-layer vertex has only one neighbor in the second layer
  have hpar3 : ∀ x p p', G.dist r x = 3 → G.dist r p = 2 → G.dist r p' = 2 →
      G.Adj p x → G.Adj p' x → p = p' := by
    intro x p p' hx hp hp' hpx hpx'
    by_contra hpp
    obtain ⟨q, hqp, hq⟩ := hpar p 1 hp
    obtain ⟨q', hqp', hq'⟩ := hpar p' 1 hp'
    by_cases hqq : q = q'
    · subst hqq
      refine no_quadrilateral G hg ?_ hqp hpx hpx'.symm hqp'.symm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
        or_false, and_true, not_false_eq_true]
      and_intros <;> intro h <;>
        first
        | (have := congrArg (G.dist r) h; omega)
        | exact absurd h ‹_›
    · refine step5_no_hexagon G hg ?_ (hL1 q hq) hqp hpx hpx'.symm hqp'.symm (hL1 q' hq').symm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
        or_false, and_true, not_false_eq_true]
      and_intros <;> intro h <;>
        first
        | (have := congrArg (G.dist r) h; omega)
        | exact absurd h ‹_›
  -- fourth-layer children of third-layer centers are independent
  have hY : ∀ w1 w2 y1 y2, w1 ∈ D → w2 ∈ D → G.dist r w1 = 3 → G.dist r w2 = 3 →
      G.dist r y1 = 4 → G.dist r y2 = 4 → G.Adj w1 y1 → G.Adj w2 y2 →
      G.Adj y1 y2 → False := by
    intro w1 w2 y1 y2 hw1 hw2 hdw1 hdw2 hdy1 hdy2 h1 h2 hyy
    have hyy' : ¬ y1 = y2 := hyy.ne
    by_cases hww : w1 = w2
    · subst hww
      exact no_triangle G hg h1 hyy h2.symm
    obtain ⟨z1, hz1, hdz1⟩ := hpar w1 2 hdw1
    obtain ⟨z2, hz2, hdz2⟩ := hpar w2 2 hdw2
    by_cases hzz : z1 = z2
    · subst hzz
      refine no_pentagon G hg ?_ hz1 h1 hyy h2.symm hz2.symm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
        or_false, and_true, not_false_eq_true]
      and_intros <;> intro h <;>
        first
        | (have := congrArg (G.dist r) h; omega)
        | exact absurd h ‹_›
    obtain ⟨q1, hq1, hdq1⟩ := hpar z1 1 hdz1
    obtain ⟨q2, hq2, hdq2⟩ := hpar z2 1 hdz2
    by_cases hqq : q1 = q2
    · subst hqq
      refine step5_no_heptagon G hg ?_ hq1 hz1 h1 hyy h2.symm hz2.symm hq2.symm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
        or_false, and_true, not_false_eq_true]
      and_intros <;> intro h <;>
        first
        | (have := congrArg (G.dist r) h; omega)
        | exact absurd h ‹_›
    · let c : Fin 9 → V := ![r, q1, z1, w1, y1, y2, w2, z2, q2]
      have hn : [r, q1, z1, w1, y1, y2, w2, z2, q2].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
          or_false, and_true, not_false_eq_true]
        and_intros <;> intro h <;>
          first
          | (have := congrArg (G.dist r) h; omega)
          | exact absurd h ‹_›
      apply hno c ⟨?_, ?_, hr, hw1, hw2⟩ rfl
      · apply List.nodup_ofFn.mp
        simpa [c, List.ofFn_succ] using hn
      · intro i
        fin_cases i
        · exact hL1 q1 hdq1
        · exact hq1
        · exact hz1
        · exact h1
        · exact hyy
        · exact h2.symm
        · exact hz2.symm
        · exact hq2.symm
        · exact (hL1 q2 hdq2).symm
  refine ⟨{y | G.dist r y = 4 ∧ (y ∈ D ∨ ∃ w ∈ D, G.dist r w = 3 ∧ G.Adj w y)},
    fun y hy => hy.1, ?_, ?_⟩
  · intro a ha b hb hab habj
    rcases ha with ⟨hda, haD | ⟨wa, hwa, hdwa, hwaa⟩⟩ <;>
      rcases hb with ⟨hdb, hbD | ⟨wb, hwb, hdwb, hwbb⟩⟩
    · exact hiD haD hbD hab habj
    · have := (hD b).unique ⟨haD, Or.inr habj⟩ ⟨hwb, Or.inr hwbb⟩
      subst this
      omega
    · have := (hD a).unique ⟨hbD, Or.inr habj.symm⟩ ⟨hwa, Or.inr hwaa⟩
      subst this
      omega
    · exact hY wa wb a b hwa hwb hdwa hdwb hda hdb hwaa hwbb habj
  · intro x hx
    change G.dist r x = 3 at hx
    by_cases hxD : x ∈ D
    · have h2 := hdeg x
      have hlt : 1 < (G.neighborFinset x).card := by
        rw [G.card_neighborFinset_eq_degree]
        omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hlt
      rw [G.mem_neighborFinset] at hu hv
      have hlay : ∀ y, G.Adj x y → G.dist r y ≠ 4 → G.dist r y = 2 := by
        intro y hy h4
        have := hadj x y hy
        have h3 : G.dist r y ≠ 3 := fun h3 => hnoL3 x y hx h3 hy
        omega
      by_cases hu4 : G.dist r u = 4
      · exact ⟨u, ⟨hu4, Or.inr ⟨x, hxD, hx, hu⟩⟩, hu⟩
      by_cases hv4 : G.dist r v = 4
      · exact ⟨v, ⟨hv4, Or.inr ⟨x, hxD, hx, hv⟩⟩, hv⟩
      exact absurd (hpar3 x u v hx (hlay u hu hu4) (hlay v hv hv4) hu.symm hv.symm) huv
    · obtain ⟨d, ⟨hdD, hdx⟩, -⟩ := hD x
      have hdx' : G.Adj d x := by
        rcases hdx with rfl | h
        · exact absurd hdD hxD
        · exact h
      have := hadj d x hdx'
      have h2 : G.dist r d ≠ 2 := fun h => hL2 d h hdD
      have h3 : G.dist r d ≠ 3 := fun h => hnoL3 d x h hx hdx'
      exact ⟨d, ⟨by omega, Or.inl hdD⟩, hdx'.symm⟩

/-- Conjecture 5.5: no finite connected graph with minimum degree at least two and girth
eight is well-ve-covered. -/
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, 2 ≤ G.degree v) → G.girth = 8 → ¬ WellVeCovered G := by
  intro V _ G _ hconn hdeg hg hw
  have hg8 : 8 ≤ G.girth := by omega
  obtain ⟨D, hD, _⟩ := exists_efficient G hw hdeg hg8
  obtain ⟨r, hr, hrdeg⟩ := low_center G hconn hw hdeg hg8 hD
  apply layer_obstruction G hconn hw hdeg hg8 r
  apply step5_layer_construction G hconn hdeg hg8 hD hr hrdeg
  intro c hc hcr
  have h9 := step4_one_low G hconn hw hdeg hg8 hD hc (hcr ▸ hrdeg)
  omega

end OMA.S_well_ve_covered_girth_eight
