import P.SuccMulChoose_M77444
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedPolynomial_5.ContainsSpecialLinear_1.ValuedLinearCoordinates
open MvPolynomial Module ValuedFieldExtensions_6 AlgebraicCoordinates_1 ValuedPolynomial_5.ContainsSpecialLinear_1
noncomputable section

variable {L : Type} [Field L] {N : ℕ}

theorem coe_basis_restrict_support_eq_monomial (s : Set (Fin (N + 1) →₀ ℕ)) (d : s) :
    ((basisRestrictSupport L s d : MvPolynomial (Fin (N + 1)) L)) = monomial d.1 1 := by
  ext m
  rw [coeff_monomial]
  by_cases hm : m ∈ s
  · have h1 : ((basisRestrictSupport L s d : MvPolynomial (Fin (N + 1)) L)).coeff m =
        (basisRestrictSupport L s).repr (basisRestrictSupport L s d) ⟨m, hm⟩ := rfl
    rw [h1, Basis.repr_self, Finsupp.single_apply]
    by_cases hdm : d.1 = m
    · rw [if_pos hdm, if_pos (Subtype.ext hdm)]
    · rw [if_neg hdm, if_neg (fun h => hdm (congrArg Subtype.val h))]
  · have h2 : (↑(basisRestrictSupport L s d : MvPolynomial (Fin (N + 1)) L).support : Set (Fin (N + 1) →₀ ℕ)) ⊆ s :=
      (basisRestrictSupport L s d).2
    rw [if_neg (fun (h : d.1 = m) => hm (h ▸ d.2))]
    by_contra h3
    exact hm (h2 (mem_support_iff.mpr h3))

theorem monomial_eq_prod_succ_pow (k : ℕ) : ∃ μ : Basis (ExtendedLieSubalgebraData N k) L (homogeneousSubmodule (Fin (N + 1)) L k),
    ∀ α, (μ α : EmbeddingParameters L N) = X 0 ^ (k - α.1.degree) * ∏ i : Fin N, X i.succ ^ α.1 i := by
  have h : restrictSupport L {d : Fin (N + 1) →₀ ℕ | d.degree = k} = homogeneousSubmodule (Fin (N + 1)) L k := by
    rw [homogeneousSubmodule_eq_finsupp_supported, restrictSupport]
  refine ⟨((basisRestrictSupport L _).map (LinearEquiv.ofEq _ _ h)).reindex (equiv_fixed_degree_exponents N k).symm, fun α => ?_⟩
  rw [Basis.reindex_apply, Equiv.symm_symm, Basis.map_apply]
  simp only [LinearEquiv.coe_ofEq_apply]
  rw [coe_basis_restrict_support_eq_monomial]
  show monomial (Finsupp.cons (k - α.1.degree) α.1) (1 : L) = _
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_succ]
  simp only [Finsupp.cons_zero, Finsupp.cons_succ]

theorem coefficient_le_degree_of_effective (d : Fin (N + 1) →₀ ℕ) (i : Fin (N + 1)) : d i ≤ d.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (f := fun j => d j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

theorem homogeneous_component_mul_homogeneous_1 (P Φ : EmbeddingParameters L N) (s : ℕ) (hΦ : Φ.IsHomogeneous s) (n : ℕ) :
    homogeneousComponent (n + s) (P * Φ) = homogeneousComponent n P * Φ := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [Finset.sum_mul, map_sum]
  have key : ∀ i, homogeneousComponent (n + s) (homogeneousComponent i P * Φ) =
      if n = i then homogeneousComponent n P * Φ else 0 := by
    intro i
    rw [homogeneousComponent_of_mem (m := n + s) (n := i + s)
      ((mem_homogeneousSubmodule _ _).2 ((homogeneousComponent_isHomogeneous i P).mul hΦ))]
    by_cases hi : n = i
    · subst hi; simp
    · have h2 : n + s ≠ i + s := by omega
      simp [h2, hi]
  simp_rw [key]
  rw [Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · rw [homogeneousComponent_eq_zero, zero_mul]
    simp only [Finset.mem_range, not_lt] at hn
    omega

theorem homogeneous_mem_of_monomials (T : Submodule L (EmbeddingParameters L N)) (n : ℕ)
    (hT : ∀ d : Fin (N + 1) →₀ ℕ, d.degree = n → monomial d (1 : L) ∈ T) (G : EmbeddingParameters L N) (hG : G.IsHomogeneous n) :
    G ∈ T := by
  rw [G.as_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : d.degree = n := by
    have := hG (mem_support_iff.1 hd)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  have : monomial d (G.coeff d) = G.coeff d • monomial d (1 : L) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (hT d exists_weighted_homogeneous_monic_relation)

theorem exists_prod_variables_eq_monomial (b : ℕ) : ∀ d : Fin (N + 1) →₀ ℕ, d.degree = b →
    ∃ q : Fin b → Fin (N + 1), (monomial d (1 : L) : EmbeddingParameters L N) = ∏ i, X (q i) := by
  induction b with
  | zero =>
    intro d hd
    refine ⟨Fin.elim0, ?_⟩
    have : d = 0 := by
      ext i
      have := coefficient_le_degree_of_effective d i
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    subst this; simp
  | succ b ih =>
    intro d hd
    obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [Finsupp.degree_eq_sum, Finset.sum_eq_zero (fun j _ => hc j)] at hd
      omega
    have hle : Finsupp.single j 1 ≤ d := by
      intro i
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · exact Nat.zero_le _
    have hsplit : d = (d - Finsupp.single j 1) + Finsupp.single j 1 := (tsub_add_cancel_of_le hle).symm
    have exists_weighted_homogeneous_monic_relation : (d - Finsupp.single j 1).degree = b := by
      have := congrArg Finsupp.degree hsplit
      rw [map_add, Finsupp.degree_single] at this
      omega
    obtain ⟨q, hq⟩ := ih _ exists_weighted_homogeneous_monic_relation
    refine ⟨Fin.cons j q, ?_⟩
    have hX : (monomial (Finsupp.single j 1) (1 : L) : EmbeddingParameters L N) = X j := by
      rw [← X_pow_eq_monomial, pow_one]
    rw [Fin.prod_univ_succ, hsplit, ← mul_one (1 : L), ← monomial_mul_monomial, hq, hX]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

theorem mul_generator_mem_successor_span (Φ : Fin (N + 1) → EmbeddingParameters L N) (a b : ℕ) (i : Fin (N + 1)) (G : EmbeddingParameters L N)
    (hG : G ∈ Submodule.span L {g | embedding_parameter_condition Φ a b g}) : G * Φ i ∈ Submodule.span L {g | embedding_parameter_condition Φ (a + 1) b g} := by
  have h1 : G * Φ i ∈ Submodule.map (LinearMap.mulRight L (Φ i)) (Submodule.span L {g | embedding_parameter_condition Φ a b g}) :=
    ⟨G, hG, rfl⟩
  rw [← Submodule.span_image] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨g, ⟨p, q, rfl⟩, rfl⟩
  refine ⟨Fin.cons i p, q, ?_⟩
  rw [Fin.prod_univ_succ]
  simp only [LinearMap.mulRight_apply, Fin.cons_zero, Fin.cons_succ]
  ring

theorem homogeneous_forms_span_of_power_relations {s b₀ : ℕ} (Φ : Fin (N + 1) → EmbeddingParameters L N) (hΦ : ∀ i, (Φ i).IsHomogeneous s)
    (A : Fin (N + 1) → Fin (N + 1) → EmbeddingParameters L N) (h : ∀ j, X j ^ b₀ = ∑ i, A j i * Φ i) (a : ℕ) :
    ∀ G : EmbeddingParameters L N, G.IsHomogeneous (a * s + (N + 1) * b₀) → G ∈ Submodule.span L {g | embedding_parameter_condition Φ a ((N + 1) * b₀) g} := by
  induction a with
  | zero =>
    refine homogeneous_mem_of_monomials _ _ fun d hd => ?_
    obtain ⟨q, hq⟩ := exists_prod_variables_eq_monomial (L := L) (0 * s + (N + 1) * b₀) d hd
    refine Submodule.subset_span ⟨Fin.elim0, fun i => q (Fin.cast (by simp) i), ?_⟩
    rw [hq]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact (Fin.prod_congr' (fun i => X (q i)) (by simp)).symm
  | succ a ih =>
    refine homogeneous_mem_of_monomials _ _ fun d hd => ?_
    obtain ⟨j, hj⟩ : ∃ j, b₀ ≤ d j := by
      by_contra hc
      push Not at hc
      have h1 : ∑ j, d j < ∑ _j : Fin (N + 1), b₀ :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hc j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finsupp.degree_eq_sum, hd] at h1
      exact absurd h1 (not_lt.2 (Nat.le_add_left _ _))
    have hle : Finsupp.single j b₀ ≤ d := by
      intro i
      rw [Finsupp.single_apply]
      split_ifs with hi
      · subst hi; exact hj
      · exact Nat.zero_le _
    have hsplit : d = (d - Finsupp.single j b₀) + Finsupp.single j b₀ := (tsub_add_cancel_of_le hle).symm
    have hm : (monomial d (1 : L) : EmbeddingParameters L N) = ∑ i, (monomial (d - Finsupp.single j b₀) (1 : L) * A j i) * Φ i := by
      conv_lhs => rw [hsplit, ← mul_one (1 : L), ← monomial_mul_monomial, ← X_pow_eq_monomial, h j]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hhom : (monomial d (1 : L) : EmbeddingParameters L N).IsHomogeneous ((a * s + (N + 1) * b₀) + s) := by
      refine isHomogeneous_monomial _ ?_
      rw [hd]; ring
    rw [← homogeneousComponent_eq_self hhom, hm, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [homogeneous_component_mul_homogeneous_1 _ _ s (hΦ i)]
    exact mul_generator_mem_successor_span Φ a _ i _ (ih _ (homogeneousComponent_isHomogeneous _ _))

theorem exists_basis_of_power_relations {s b₀ : ℕ} (Φ : Fin (N + 1) → EmbeddingParameters L N) (hΦ : ∀ i, (Φ i).IsHomogeneous s)
    (A : Fin (N + 1) → Fin (N + 1) → EmbeddingParameters L N) (h : ∀ j, X j ^ b₀ = ∑ i, A j i * Φ i) (a k : ℕ)
    (hk : k = a * s + (N + 1) * b₀) :
    ∃ g : Basis (ExtendedLieSubalgebraData N k) L (homogeneousSubmodule (Fin (N + 1)) L k), ∀ α, embedding_parameter_condition Φ a ((N + 1) * b₀) (g α) := by
  subst hk
  obtain ⟨μ, -⟩ := monomial_eq_prod_succ_pow (L := L) (N := N) (a * s + (N + 1) * b₀)
  let S : Set (homogeneousSubmodule (Fin (N + 1)) L (a * s + (N + 1) * b₀)) :=
    {v | embedding_parameter_condition Φ a ((N + 1) * b₀) (v : EmbeddingParameters L N)}
  obtain ⟨B, hBS, hlo_136, hli⟩ := exists_linearIndependent L S
  have h_loc_2541 : (homogeneousSubmodule (Fin (N + 1)) L (a * s + (N + 1) * b₀)).subtype '' S =
      {g | embedding_parameter_condition Φ a ((N + 1) * b₀) g} := by
    ext g
    constructor
    · rintro ⟨v, wed_100, rfl⟩
      exact wed_100
    · intro hg
      refine ⟨⟨g, ?_⟩, hg, rfl⟩
      obtain ⟨p, q, rfl⟩ := hg
      have h1 := IsHomogeneous.prod Finset.univ (fun i => Φ (p i)) (fun _ => s) (fun i _ => hΦ (p i))
      have h2 := IsHomogeneous.prod Finset.univ (fun i => (X (q i) : EmbeddingParameters L N)) (fun _ => 1)
        (fun i _ => isHomogeneous_X L (q i))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1 h2
      rw [mem_homogeneousSubmodule]
      exact h1.mul h2
  have htop : ⊤ ≤ Submodule.span L
      (Set.range ((↑) : B → homogeneousSubmodule (Fin (N + 1)) L (a * s + (N + 1) * b₀))) := by
    rw [Subtype.range_coe, hlo_136]
    rintro v -
    have wed_100 : (v : EmbeddingParameters L N) ∈ Submodule.span L {g | embedding_parameter_condition Φ a ((N + 1) * b₀) g} :=
      homogeneous_forms_span_of_power_relations Φ hΦ A h a v ((mem_homogeneousSubmodule _ _).1 v.2)
    rw [← h_loc_2541, Submodule.span_image] at wed_100
    obtain ⟨w, hw, hwv⟩ := wed_100
    have h_loc_15264 : w = v := Subtype.ext hwv
    rwa [← h_loc_15264]
  let map_polynomial_family_comp := Basis.mk hli htop
  refine ⟨map_polynomial_family_comp.reindex (map_polynomial_family_comp.indexEquiv μ), fun α => ?_⟩
  rw [Basis.reindex_apply, Basis.mk_apply]
  exact hBS (Subtype.property _)

end
end ValuedPolynomial_5.ContainsSpecialLinear_1.ValuedLinearCoordinates
