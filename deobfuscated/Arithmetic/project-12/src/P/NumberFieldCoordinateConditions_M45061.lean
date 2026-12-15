import P.MapProductLeDegreeFiltration_M38354
import P.SeparatingFormFamily_M85440

noncomputable section

namespace w_arith.PlaneOctic_1

open NumberField IsDedekindDomain Height Module w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field w_arith.BaseValGeom w_arith.ValueGroupArithmetic

namespace local_equation_condition_holds

theorem exists_realization_with_prescribed_basis {k : Type} [Field k] [CharZero k] (S : Set k) (hS : S.Countable) :
    Nonempty (Subfield.closure S →+* ℂ) := by
  set com_109 := Subfield.closure S
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ com_109
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℤ ℂ
  have matrix_comparison_of_local_data : Cardinal.mk com_109 ≤ Cardinal.aleph0 :=
    (Subfield.cardinalMk_closure_le_max S).trans (max_le hS.le_aleph0 le_rfl)
  have hC : Cardinal.mk ℂ = Cardinal.mk t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht (by simp)
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
  have hst : Cardinal.mk s ≤ Cardinal.mk t := by
    rw [← hC, Cardinal.mk_complex]
    exact ((Cardinal.mk_set_le s).trans matrix_comparison_of_local_data).trans Cardinal.aleph0_lt_continuum.le
  obtain ⟨j⟩ := hst
  have hind : AlgebraicIndependent ℤ (fun x : s => (j x : ℂ)) := ht.1.comp _ j.injective
  let R := Algebra.adjoin ℤ (Set.range (Subtype.val : s → com_109))
  let g : R →+* ℂ := ((MvPolynomial.aeval fun x : s => (j x : ℂ)).comp
    hs.1.aevalEquiv.symm.toAlgHom).toRingHom
  have hg : Function.Injective g :=
    Function.Injective.comp (f := hs.1.aevalEquiv.symm) hind hs.1.aevalEquiv.symm.injective
  let _ : Algebra R ℂ := g.toAlgebra
  have : Module.IsTorsionFree R ℂ := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (hg (by rw [map_zero]; exact h))
    · exact Or.inr h
  have : Module.IsTorsionFree R com_109 := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (Subtype.ext (by simpa using h))
    · exact Or.inr h
  have : Algebra.IsAlgebraic R com_109 := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R := R) (S := com_109) (M := ℂ)).toRingHom⟩

open Polynomial IntermediateField

def ev {com_109 K : Type} [Field com_109] [Field K] (σ : com_109 →+* K) (t y : K) : com_109[X][X] →+* K :=
  eval₂RingHom (eval₂RingHom σ t) y

def Num_100 {com_109 K : Type} [Field com_109] [Field K] (σ : com_109 →+* K) (t y : K) (pair_eq_code_of_equality : com_109[X]) : Prop :=
  y ^ 2 = pair_eq_code_of_equality.eval₂ σ t ∧ ∀ A B : com_109[X], A.eval₂ σ t + B.eval₂ σ t * y = 0 → A = 0 ∧ B = 0

theorem nat_degree_mod_quadratic_le_one {com_109 : Type} [Field com_109] (pair_eq_code_of_equality : com_109[X]) (G : com_109[X][X]) :
    (G %ₘ (X ^ 2 - C pair_eq_code_of_equality)).natDegree ≤ 1 := by
  have hm : (X ^ 2 - C pair_eq_code_of_equality : com_109[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have h1 : (X ^ 2 - C pair_eq_code_of_equality : com_109[X][X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow_sub_C, natDegree_one] at this
    exact two_ne_zero this
  have := natDegree_modByMonic_lt G hm h1
  rw [natDegree_X_pow_sub_C] at this
  omega

theorem eval_eq_quadratic_remainder {com_109 K : Type} [Field com_109] [Field K] {σ : com_109 →+* K} {t y : K} {pair_eq_code_of_equality : com_109[X]}
    (hy : y ^ 2 = pair_eq_code_of_equality.eval₂ σ t) (G : com_109[X][X]) :
    ev σ t y G = ((G %ₘ (X ^ 2 - C pair_eq_code_of_equality)).coeff 0).eval₂ σ t +
      ((G %ₘ (X ^ 2 - C pair_eq_code_of_equality)).coeff 1).eval₂ σ t * y := by
  have hm : (X ^ 2 - C pair_eq_code_of_equality : com_109[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hq : ev σ t y (X ^ 2 - C pair_eq_code_of_equality) = 0 := by simp [ev, hy]
  have hG : ev σ t y G = ev σ t y (G %ₘ (X ^ 2 - C pair_eq_code_of_equality)) := by
    conv_lhs => rw [← modByMonic_add_div G (X ^ 2 - C pair_eq_code_of_equality)]
    rw [map_add, map_mul, hq, zero_mul, add_zero]
  rw [hG]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (nat_degree_mod_quadratic_le_one pair_eq_code_of_equality G)]
  simp only [ev, map_add, map_mul, coe_eval₂RingHom, eval₂_C, eval₂_X]
  ring

theorem eval_eq_zero_iff_mod_quadratic_eq_zero {com_109 K : Type} [Field com_109] [Field K] {σ : com_109 →+* K} {t y : K} {pair_eq_code_of_equality : com_109[X]}
    (h : Num_100 σ t y pair_eq_code_of_equality) (G : com_109[X][X]) : ev σ t y G = 0 ↔ G %ₘ (X ^ 2 - C pair_eq_code_of_equality) = 0 := by
  rw [eval_eq_quadratic_remainder h.1]
  constructor
  · intro h0
    obtain ⟨hA, hB⟩ := h.2 _ _ h0
    rw [eq_X_add_C_of_natDegree_le_one (nat_degree_mod_quadratic_le_one pair_eq_code_of_equality G), hA, hB]
    simp
  · intro h0
    simp [h0]

theorem sta_101 {com_109 K K' : Type} [Field com_109] [Field K] [Field K'] {σ : com_109 →+* K} {t y : K}
    {σ' : com_109 →+* K'} {t' y' : K'} {pair_eq_code_of_equality : com_109[X]} (h : Num_100 σ t y pair_eq_code_of_equality) (h' : Num_100 σ' t' y' pair_eq_code_of_equality)
    (G : com_109[X][X]) : ev σ t y G = 0 ↔ ev σ' t' y' G = 0 := by
  rw [eval_eq_zero_iff_mod_quadratic_eq_zero h, eval_eq_zero_iff_mod_quadratic_eq_zero h']

theorem alg_100 {k K : Type} [Field k] [Field K] [Algebra k K] {f : k[X]} {t y : K}
    (h : BaseValGeom.polynomial_point_condition f t y) (A B : k[X]) (hAB : aeval t A + aeval t B * y = 0) :
    A = 0 ∧ B = 0 := by
  obtain ⟨ht, h_loc_18247, -, h2⟩ := h
  have hB : B = 0 := by
    by_contra hB
    have hb : aeval t B ≠ 0 := fun h0 => ht ⟨B, hB, h0⟩
    have hmem : ∀ P : k[X], aeval t P ∈ k⟮t⟯ := fun P =>
      IntermediateField.algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)
    have hy : y ∈ k⟮t⟯ := by
      have : y = -(aeval t A) / aeval t B := by
        field_simp
        linear_combination hAB
      rw [this]
      exact div_mem (neg_mem (hmem A)) (hmem B)
    have htop : k⟮t⟯ = ⊤ := by
      rw [← h_loc_18247]
      refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2
        (IntermediateField.mem_adjoin_pair_left k t y)) ?_
      refine IntermediateField.adjoin_le_iff.2 ?_
      intro z hz
      rcases hz with rfl | hz
      · exact IntermediateField.mem_adjoin_simple_self k z
      · rw [Set.mem_singleton_iff.1 hz]; exact hy
    have := IntermediateField.finrank_eq_one_iff_eq_top.2 htop
    omega
  subst hB
  refine ⟨?_, rfl⟩
  by_contra hA
  exact ht ⟨A, hA, by simpa using hAB⟩

theorem prime_window_of_map {com_109 k K : Type} [Field com_109] [Field k] [Field K] [Algebra k K] {f : k[X]} {t y : K}
    (h : BaseValGeom.polynomial_point_condition f t y) (φ : com_109 →+* k) (pair_eq_code_of_equality : com_109[X]) (hf : pair_eq_code_of_equality.map φ = f) :
    Num_100 ((algebraMap k K).comp φ) t y pair_eq_code_of_equality := by
  refine ⟨?_, fun A B hAB => ?_⟩
  · rw [h.2.2.1, ← hf, aeval_def, eval₂_map]
  · rw [← eval₂_map, ← eval₂_map, ← aeval_def, ← aeval_def] at hAB
    obtain ⟨hA, hB⟩ := alg_100 h _ _ hAB
    exact ⟨(Polynomial.map_eq_zero_iff φ.injective).1 hA,
      (Polynomial.map_eq_zero_iff φ.injective).1 hB⟩

theorem eval_frobenius_scaling {com_109 k K : Type} [Field com_109] [Field k] [Field K] (τ : k →+* K) (φ : com_109 →+* k)
    (t y : K) (G : com_109[X][X]) : ev τ t y (G.map (mapRingHom φ)) = ev (τ.comp φ) t y G := by
  simp only [ev, coe_eval₂RingHom, eval₂_map]
  congr 1
  ext P
  · simp
  · simp

theorem map_four_term_expression {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (u : Fin 4 → R) :
    four_term_expression (fun i => g (u i)) = g (four_term_expression u) := by
  simp only [four_term_expression, theta_quartic_addition_formula, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem four_term_expression_smul_1 {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    four_term_expression (fun i => c * u i) = c ^ 8 * four_term_expression u := by
  simp only [four_term_expression, theta_quartic_addition_formula]
  ring

theorem eval_weighted_homogeneous_scale {k L : Type} [Field k] [Field L] [Algebra k L] (N : ℕ) (a b : Fin 4 → L) (lam : L)
    (hl : lam ≠ 0) (hab : ∀ i, a i = lam * b i) :
    (four_term_relation k a → four_term_relation k b) ∧ ((system_label_condition fun i => a i ^ N) → system_label_condition fun i => b i ^ N) ∧
      ((admissible_quadruple fun i => b i ^ N) → admissible_quadruple fun i => a i ^ N) := by
  have hN : lam ^ N ≠ 0 := pow_ne_zero _ hl
  have hp : ∀ i, a i ^ N = lam ^ N * b i ^ N := fun i => by rw [hab, mul_pow]
  refine ⟨fun ⟨i, j, h⟩ => ⟨i, j, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨?_, ?_, ?_⟩, fun ⟨j, h⟩ => ⟨j, ?_⟩⟩
  · by_cases hb : b j = 0
    · exfalso
      apply h
      rw [hab j, hb, mul_zero, div_zero]
      exact isAlgebraic_zero
    · rwa [hab i, hab j, mul_div_mul_left _ _ hl] at h
  · have : ∑ i, a i ^ N = lam ^ N * ∑ i, b i ^ N := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hp i
    rw [this] at h1
    exact (mul_eq_zero.1 h1).resolve_left hN
  · intro i hi
    apply h2 i
    beta_reduce at hi ⊢
    rw [hp, hi, mul_zero]
  · intro i j hij hs
    apply h3 i j hij
    beta_reduce at hs ⊢
    rw [hp, hp, ← mul_add, hs, mul_zero]
  · have : (fun i => a i ^ N) ∘ conjugate_dual_list_criterion j =
        fun i => lam ^ N * ((fun i => b i ^ N) ∘ conjugate_dual_list_criterion j) i := by
      ext i
      simp [hp]
    rw [this, four_term_expression_smul_1, h, mul_zero]

theorem transfer {com_109 k L L' R : Type} [Field com_109] [Field k] [Field L] [Algebra k L] [Field L']
    [Algebra ℂ L'] [CommRing R] [Algebra com_109 R] (φ : R →+* L) (ψ : R →+* L') (σ : com_109 →+* k)
    (e : com_109 →+* ℂ) (hφ : ∀ c, φ (algebraMap com_109 R c) = algebraMap k L (σ c))
    (hψ : ∀ c, ψ (algebraMap com_109 R c) = algebraMap ℂ L' (e c))
    (exists_det_difference_representation : ∀ r, φ r = 0 ↔ ψ r = 0)
    (coefficient_linear_map_3 : ∀ r s (c : ℂ), ψ s ≠ 0 → ψ r = algebraMap ℂ L' c * ψ s → ∃ c0, c = e c0)
    (hC : IsCurveFunctionField ℂ L') (hg : prime_matrix_condition_of_siegel_geometry ℂ L' ≤ 1) (hP : field_place_condition ℂ) (N : ℕ) (hN : 7 ≤ N)
    (α : Fin 4 → R) (hm : four_term_relation k fun i => φ (α i)) (hp : system_label_condition fun i => φ (α i) ^ N) :
    admissible_quadruple fun i => φ (α i) ^ N := by
  have hk : ∀ r r', φ r = φ r' ↔ ψ r = ψ r' := fun r r' => by
    rw [← sub_eq_zero, ← map_sub, exists_det_difference_representation, map_sub, sub_eq_zero]
  obtain ⟨h1, h2, h3⟩ := hp
  have hp' : system_label_condition fun i => ψ (α i) ^ N := by
    refine ⟨?_, fun i hi => h2 i ?_, fun i j hij hs => h3 i j hij ?_⟩
    · have : φ (∑ i, α i ^ N) = 0 := by simpa using h1
      simpa using (exists_det_difference_representation _).1 this
    · have : ψ (α i ^ N) = 0 := by simpa using hi
      simpa using (exists_det_difference_representation _).2 this
    · have : ψ (α i ^ N + α j ^ N) = 0 := by simpa using hs
      simpa using (exists_det_difference_representation _).2 this
  have hm' : four_term_relation ℂ fun i => ψ (α i) := by
    obtain ⟨i, j, hij⟩ := hm
    refine ⟨i, j, fun halg => hij ?_⟩
    obtain ⟨c, hc⟩ := hC.2 _ halg
    have hj : ψ (α j) ≠ 0 := fun h0 =>
      hp'.2.1 j (by beta_reduce; rw [h0]; exact zero_pow (by omega))
    have hr : ψ (α i) = algebraMap ℂ L' c * ψ (α j) := by rw [hc, div_mul_cancel₀ _ hj]
    obtain ⟨c0, rfl⟩ := coefficient_linear_map_3 _ _ _ hj hr
    have : ψ (α i) = ψ (algebraMap com_109 R c0 * α j) := by rw [map_mul, hψ, hr]
    rw [← hk, map_mul, hφ] at this
    have hj' : φ (α j) ≠ 0 := fun h0 => h2 j (by beta_reduce; rw [h0]; exact zero_pow (by omega))
    beta_reduce
    rw [this, mul_div_cancel_right₀ _ hj']
    exact isAlgebraic_algebraMap _
  obtain ⟨j, hj⟩ := hP L' N (fun i => ψ (α i)) hN hC hg hm' hp'
  refine ⟨j, ?_⟩
  have key : ∀ {S : Type} [CommRing S] (g : R →+* S), four_term_expression ((fun i => g (α i) ^ N) ∘ conjugate_dual_list_criterion j) =
      g (four_term_expression ((fun i => α i ^ N) ∘ conjugate_dual_list_criterion j)) := by
    intro S _ g
    rw [← map_four_term_expression]
    congr 1
    ext i
    simp
  rw [key] at hj ⊢
  exact (exists_det_difference_representation _).2 hj

theorem exists_nonzero_coeff_expansion {com_109 : Type} [Field com_109] (e : com_109 →+* ℂ) (P Q : com_109[X]) (c : ℂ) (hQ : Q ≠ 0)
    (h : P.map e = C c * Q.map e) : ∃ c0, c = e c0 := by
  obtain ⟨n, hn⟩ : ∃ n, Q.coeff n ≠ 0 := by
    by_contra h'
    exact hQ (Polynomial.ext fun n => by simpa using not_exists_not.1 h' n)
  refine ⟨P.coeff n / Q.coeff n, ?_⟩
  have := congrArg (fun p => p.coeff n) h
  simp only [coeff_map, coeff_C_mul] at this
  rw [map_div₀, this, mul_div_cancel_right₀ _ ((map_ne_zero e).2 hn)]

theorem polynomial_expression_bound_map_of_monomials {com_109 L' : Type} [Field com_109] [Field L'] [Algebra ℂ L'] (e : com_109 →+* ℂ) (pair_eq_code_of_equality : com_109[X])
    {t' y' : L'} (hD : BaseValGeom.polynomial_point_condition (pair_eq_code_of_equality.map e) t' y') (r s : com_109[X][X]) (c : ℂ)
    (hs : ev ((algebraMap ℂ L').comp e) t' y' s ≠ 0)
    (h : ev ((algebraMap ℂ L').comp e) t' y' r =
      algebraMap ℂ L' c * ev ((algebraMap ℂ L').comp e) t' y' s) : ∃ c0, c = e c0 := by
  have hy : y' ^ 2 = pair_eq_code_of_equality.eval₂ ((algebraMap ℂ L').comp e) t' := (prime_window_of_map hD e pair_eq_code_of_equality rfl).1
  rw [eval_eq_quadratic_remainder hy] at h hs
  rw [eval_eq_quadratic_remainder hy] at h
  generalize (r %ₘ (X ^ 2 - C pair_eq_code_of_equality)).coeff 0 = A1 at h
  generalize (r %ₘ (X ^ 2 - C pair_eq_code_of_equality)).coeff 1 = vector_submodule_of_matrix at h
  generalize (s %ₘ (X ^ 2 - C pair_eq_code_of_equality)).coeff 0 = A2 at h hs
  generalize (s %ₘ (X ^ 2 - C pair_eq_code_of_equality)).coeff 1 = differential_field_condition_11 at h hs
  simp only [← eval₂_map, ← aeval_def] at h hs
  have := alg_100 hD (A1.map e - C c * A2.map e) (vector_submodule_of_matrix.map e - C c * differential_field_condition_11.map e) (by
    simp only [map_sub, map_mul, aeval_C]
    linear_combination h)
  by_cases hA : A2 = 0
  · have hB : differential_field_condition_11 ≠ 0 := by
      rintro rfl
      apply hs
      simp [hA]
    exact exists_nonzero_coeff_expansion e vector_submodule_of_matrix differential_field_condition_11 c hB (sub_eq_zero.1 this.2)
  · exact exists_nonzero_coeff_expansion e A1 A2 c hA (sub_eq_zero.1 this.1)

theorem exists_field_extension_of_local_equations {com_109 : Type} [Field com_109] (e : com_109 →+* ℂ) (pair_eq_code_of_equality : com_109[X]) (hsq : Squarefree (pair_eq_code_of_equality.map e))
    (exists_weighted_homogeneous_monic_relation : (pair_eq_code_of_equality.map e).natDegree = 3) (h_mem_1209 : is_local_equation_pair) (h_loc_21030 : SeparatingFormFamily) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra ℂ L') (t' y' : L'), IsCurveFunctionField ℂ L' ∧
      prime_matrix_condition_of_siegel_geometry ℂ L' ≤ 1 ∧ BaseValGeom.polynomial_point_condition (pair_eq_code_of_equality.map e) t' y' := by
  obtain ⟨L', _, _, t', y', hC, hD⟩ := h_loc_21030 ℂ (pair_eq_code_of_equality.map e) hsq (by omega)
  refine ⟨L', _, _, t', y', hC, ?_, hD⟩
  rw [h_mem_1209 ℂ L' (pair_eq_code_of_equality.map e) t' y' hsq (by omega) hD, exists_weighted_homogeneous_monic_relation]

theorem exists_spanning_families_of_power_bound {k L : Type} [Field k] [Field L] [Algebra k L] (t y : L) (z : L)
    (hz : z ∈ Algebra.adjoin k {t, y}) : ∃ G : k[X][X], z = ev (algebraMap k L) t y G := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨C X, by simp [ev]⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨X, by simp [ev]⟩
  | algebraMap r => exact ⟨C (C r), by simp [ev]⟩
  | add x y' _ _ hx hy =>
    obtain ⟨G, rfl⟩ := hx
    obtain ⟨H, rfl⟩ := hy
    exact ⟨G + H, by rw [map_add]⟩
  | mul x y' _ _ hx hy =>
    obtain ⟨G, rfl⟩ := hx
    obtain ⟨H, rfl⟩ := hy
    exact ⟨G * H, by rw [map_mul]⟩

theorem exists_independent_span_expansion {k L : Type} [Field k] [Field L] [Algebra k L] {f : k[X]} {t y : L}
    (hD : BaseValGeom.polynomial_point_condition f t y) (x : L) : ∃ G D : k[X][X],
      x = ev (algebraMap k L) t y G / ev (algebraMap k L) t y D := by
  have hx : x ∈ k⟮t, y⟯ := by rw [hD.2.1]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  obtain ⟨G, rfl⟩ := exists_spanning_families_of_power_bound t y r hr
  obtain ⟨D, rfl⟩ := exists_spanning_families_of_power_bound t y s hs
  exact ⟨G, D, rfl⟩

theorem exists_common_field_of_same_relations {A L : Type} [CommRing A] [Field L] (g : A →+* L) (a : Fin 4 → L)
    (h0 : ∀ i, a i ≠ 0) (hr : ∀ i, ∃ r s, a i = g r / g s) :
    ∃ (lam : L) (G : Fin 4 → A), lam ≠ 0 ∧ ∀ i, a i = lam * g (G i) := by
  choose r s hrs using hr
  have hs : ∀ i, g (s i) ≠ 0 := fun i h => h0 i (by rw [hrs i, h, div_zero])
  have hP : ∀ i, ∏ j ∈ Finset.univ.erase i, g (s j) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.2 fun j _ => hs j
  refine ⟨(∏ j, g (s j))⁻¹, fun i => r i * ∏ j ∈ Finset.univ.erase i, s j,
    inv_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => hs j), fun i => ?_⟩
  rw [hrs i, map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ (fun j => g (s j))
    (Finset.mem_univ i)]
  have := hs i
  have := hP i
  field_simp

theorem exists_polynomial_over_subring_1 {k : Type} [Field k] (com_109 : Subfield k) (P : k[X]) (h : ∀ n, P.coeff n ∈ com_109) :
    ∃ P0 : com_109[X], P0.map com_109.subtype = P := by
  have : P ∈ lifts com_109.subtype := (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h n⟩, rfl⟩
  exact (mem_lifts _).1 this

theorem exists_bivariate_lift_of_coeff_mem {k : Type} [Field k] (com_109 : Subfield k) (G : k[X][X])
    (h : ∀ n m, (G.coeff n).coeff m ∈ com_109) :
    ∃ period_function_space : com_109[X][X], period_function_space.map (mapRingHom com_109.subtype) = G := by
  have : G ∈ lifts (mapRingHom com_109.subtype) := (lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨P, hP⟩ := exists_polynomial_over_subring_1 com_109 (G.coeff n) (h n)
    exact ⟨P, hP⟩
  exact (mem_lifts _).1 this

theorem squarefree_curve_relation (h_mem_1209 : is_local_equation_pair) (h_loc_21030 : SeparatingFormFamily) (h_loc_13446 : field_place_condition ℂ) {k L : Type} [Field k]
    [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L) (hN : 7 ≤ N) (f : k[X])
    (t y : L) (hsq : Squarefree f) (exists_weighted_homogeneous_monic_relation : f.natDegree = 3) (hD : BaseValGeom.polynomial_point_condition f t y)
    (hm : four_term_relation k a) (hp : system_label_condition fun i => a i ^ N) : admissible_quadruple fun i => a i ^ N := by
  have h0 : ∀ i, a i ≠ 0 := fun i hi =>
    hp.2.1 i (by beta_reduce; rw [hi]; exact zero_pow (by omega))
  obtain ⟨lam, G, hl, hG⟩ := exists_common_field_of_same_relations (ev (algebraMap k L) t y) a h0 (fun i => exists_independent_span_expansion hD (a i))
  set S : Set k := Set.range (fun p : Fin 4 × ℕ × ℕ => ((G p.1).coeff p.2.1).coeff p.2.2) ∪
    Set.range f.coeff
  have hS : S.Countable := (Set.countable_range _).union (Set.countable_range _)
  set com_109 := Subfield.closure S
  obtain ⟨e⟩ := exists_realization_with_prescribed_basis S hS
  have hmem : ∀ x ∈ S, x ∈ com_109 := fun x hx => Subfield.subset_closure hx
  choose period_function_space hne_106 using fun i =>
    exists_bivariate_lift_of_coeff_mem com_109 (G i) fun n m => hmem _ (Set.mem_union_left _ ⟨(i, n, m), rfl⟩)
  obtain ⟨pair_eq_code_of_equality, eq_zero_of_rat_mul_integral⟩ := exists_polynomial_over_subring_1 com_109 f fun n => hmem _ (Set.mem_union_right _ ⟨n, rfl⟩)
  have hsep : pair_eq_code_of_equality.Separable := (separable_map com_109.subtype).1
    (eq_zero_of_rat_mul_integral ▸ PerfectField.separable_iff_squarefree.2 hsq)
  have h_loc_10885 : Squarefree (pair_eq_code_of_equality.map e) := ((separable_map e).2 hsep).squarefree
  have h_le_1208 : (pair_eq_code_of_equality.map e).natDegree = 3 := by
    rw [natDegree_map, ← natDegree_map com_109.subtype, eq_zero_of_rat_mul_integral, exists_weighted_homogeneous_monic_relation]
  obtain ⟨L', _, _, t', y', hC, hg, hD'⟩ := exists_field_extension_of_local_equations e pair_eq_code_of_equality h_loc_10885 h_le_1208 h_mem_1209 h_loc_21030
  have hlo_168 := prime_window_of_map hD com_109.subtype pair_eq_code_of_equality eq_zero_of_rat_mul_integral
  have h_loc_22669 := prime_window_of_map hD' e pair_eq_code_of_equality rfl
  have hb : ∀ i, a i = lam * ev ((algebraMap k L).comp com_109.subtype) t y (period_function_space i) := fun i => by
    rw [hG i, ← hne_106 i, eval_frobenius_scaling]
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := eval_weighted_homogeneous_scale (k := k) N a _ lam hl hb
  refine mul_vec_eq_zero_of_det_ne_zero (transfer (ev ((algebraMap k L).comp com_109.subtype) t y)
    (ev ((algebraMap ℂ L').comp e) t' y') com_109.subtype e ?_ ?_ (sta_101 hlo_168 h_loc_22669) (polynomial_expression_bound_map_of_monomials e pair_eq_code_of_equality hD')
    hC hg h_loc_13446 N hN period_function_space (s1 hm) (s2 hp))
  · intro c
    simp [ev, Polynomial.algebraMap_apply]
  · intro c
    simp [ev, Polynomial.algebraMap_apply]

theorem rational_generator_relation (h_mem_1209 : is_local_equation_pair) (h_loc_21030 : SeparatingFormFamily) (h_loc_13446 : field_place_condition ℂ) {k L : Type} [Field k]
    [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L) (hN : 7 ≤ N) (t : L)
    (ht : k⟮t⟯ = ⊤) (hm : four_term_relation k a) (hp : system_label_condition fun i => a i ^ N) :
    admissible_quadruple fun i => a i ^ N := by
  have h0 : ∀ i, a i ≠ 0 := fun i hi =>
    hp.2.1 i (by beta_reduce; rw [hi]; exact zero_pow (by omega))
  have combine_arithmetic_bounds : ∀ x : L, x ∈ k⟮t⟯ := fun x => by rw [ht]; trivial
  have trace_bound_of_entry_bounds : Transcendental k t := by
    intro halg
    have := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    obtain ⟨i, j, hij⟩ := hm
    apply hij
    exact IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (⟨_, combine_arithmetic_bounds (a i / a j)⟩ : k⟮t⟯))
  have hrep : ∀ i, ∃ r s : k[X], a i = eval₂RingHom (algebraMap k L) t r /
      eval₂RingHom (algebraMap k L) t s := fun i => by
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k _).1 (combine_arithmetic_bounds (a i))
    exact ⟨r, s, by rw [hrs, aeval_def, aeval_def]; rfl⟩
  obtain ⟨lam, G, hl, hG⟩ := exists_common_field_of_same_relations (eval₂RingHom (algebraMap k L) t) a h0 hrep
  set S : Set k := Set.range (fun p : Fin 4 × ℕ => (G p.1).coeff p.2)
  have hS : S.Countable := Set.countable_range _
  set com_109 := Subfield.closure S
  obtain ⟨e⟩ := exists_realization_with_prescribed_basis S hS
  choose period_function_space hne_106 using fun i => exists_polynomial_over_subring_1 com_109 (G i) fun n => Subfield.subset_closure ⟨(i, n), rfl⟩
  set pair_eq_code_of_equality : com_109[X] := X ^ 3 - C 1
  have hfC : pair_eq_code_of_equality.map e = X ^ 3 - C 1 := by simp [pair_eq_code_of_equality]
  have h_loc_10885 : Squarefree (pair_eq_code_of_equality.map e) := by
    rw [hfC]
    exact (separable_X_pow_sub_C (1 : ℂ) (by norm_num) one_ne_zero).squarefree
  have h_le_1208 : (pair_eq_code_of_equality.map e).natDegree = 3 := by rw [hfC, natDegree_X_pow_sub_C]
  obtain ⟨L', _, _, t', y', hC, hg, hD'⟩ := exists_field_extension_of_local_equations e pair_eq_code_of_equality h_loc_10885 h_le_1208 h_mem_1209 h_loc_21030
  have h_loc_22669 := prime_window_of_map hD' e pair_eq_code_of_equality rfl
  let φ : com_109[X] →+* L := eval₂RingHom ((algebraMap k L).comp com_109.subtype) t
  let ψ : com_109[X] →+* L' := eval₂RingHom ((algebraMap ℂ L').comp e) t'
  have hb : ∀ i, a i = lam * φ (period_function_space i) := fun i => by
    rw [hG i, ← hne_106 i]
    simp [φ, eval₂_map]
  have exists_det_difference_representation : ∀ r, φ r = 0 ↔ ψ r = 0 := by
    intro r
    have h1 : φ r = 0 ↔ r = 0 := by
      constructor
      · intro h
        by_contra hr
        apply trace_bound_of_entry_bounds
        refine ⟨r.map com_109.subtype, (Polynomial.map_ne_zero_iff com_109.subtype.injective).2 hr, ?_⟩
        rw [aeval_def, eval₂_map]
        exact h
      · rintro rfl
        simp
    have h2 : ψ r = 0 ↔ r = 0 := by
      constructor
      · intro h
        exact (h_loc_22669.2 r 0 (by simpa [ψ] using h)).1
      · rintro rfl
        simp
    rw [h1, h2]
  have coefficient_linear_map_3 : ∀ r s (c : ℂ), ψ s ≠ 0 → ψ r = algebraMap ℂ L' c * ψ s → ∃ c0, c = e c0 :=
    fun r s c hs h => polynomial_expression_bound_map_of_monomials e pair_eq_code_of_equality hD' (C r) (C s) c (by simpa [ev, ψ] using hs)
      (by simpa [ev, ψ] using h)
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := eval_weighted_homogeneous_scale (k := k) N a _ lam hl hb
  exact mul_vec_eq_zero_of_det_ne_zero (transfer φ ψ com_109.subtype e (fun c => by simp [φ]) (fun c => by simp [ψ]) exists_det_difference_representation coefficient_linear_map_3
    hC hg h_loc_13446 N hN period_function_space (s1 hm) (s2 hp))

end local_equation_condition_holds

theorem local_equation_condition_holds : local_equation_condition_1 := by
  intro h_le_2504 h_mem_1209 h_loc_21030 h_loc_13446 k _ _ _ L _ _ N a hN h_loc_11649 hgen hm hp
  rcases h_le_2504 k L h_loc_11649 hgen with ⟨t, ht⟩ | ⟨f, t, y, hsq, exists_weighted_homogeneous_monic_relation, hD⟩
  · exact local_equation_condition_holds.rational_generator_relation h_mem_1209 h_loc_21030 h_loc_13446 N a hN t ht hm hp
  · exact local_equation_condition_holds.squarefree_curve_relation h_mem_1209 h_loc_21030 h_loc_13446 N a hN f t y hsq exists_weighted_homogeneous_monic_relation hD hm hp

end w_arith.PlaneOctic_1
