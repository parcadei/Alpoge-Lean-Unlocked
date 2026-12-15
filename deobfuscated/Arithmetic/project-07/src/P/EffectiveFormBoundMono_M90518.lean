module
public import P.DerivationExtensionCriterion_M12791
public import P.ResidueCongrMul_M76217
public import P.Jump_M35996
public import P.ExistsSpanningMatrixDecomposition_M44231

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
open AbcStatement_1 Module w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
open w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation
open w_arith.V.weighted_order_bound.is_surjective_mod_prime (exists_alg_closed_valuation_extension)
open Fintype (card)

private theorem effective_form_bound_mono {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : Bounded_1 g P)
    (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : Alg_102 g y x) (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hb hg, he⟩

private theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    Alg_102 g y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X_same]
    simpa using Nat.one_le_two_pow

private theorem alg_103 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    Alg_102 g y 1 := by
  classical
  have eva_108 : (Finsupp.single (none : Option τ) 1) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  set P : MvPolynomial (Option τ) ℤ := MvPolynomial.X none - 1 with hP
  have hc : ∀ a, P.coeff a = (if Finsupp.single none 1 = a then 1 else 0) - if 0 = a then 1 else 0 :=
    fun a => by rw [hP, MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_one]
  refine ⟨P, fun h => ?_, ⟨?_, ?_⟩, by simp [hP]⟩
  · have h0 := hc 0
    rw [h, if_neg eva_108, if_pos rfl] at h0
    simp at h0
  · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_one]
    simpa using hg
  · calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ a ∈ {Finsupp.single none 1, 0}, (P.coeff a).natAbs := by
          refine Finset.sum_le_sum_of_subset fun a ha => ?_
          rw [MvPolynomial.mem_support_iff, hc] at ha
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra h
          push_neg at h
          rw [if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)] at ha
          exact ha (sub_self 0)
      _ = 2 := by
          rw [Finset.sum_pair eva_108, hc, hc, if_pos rfl, if_neg eva_108.symm, if_neg eva_108, if_pos rfl]
          norm_num
      _ ≤ 2 ^ g := by simpa using Nat.pow_le_pow_right two_pos hg

private theorem algebraic_size_indicator {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) (p : Prop)
    [Decidable p] : Alg_102 g y (if p then 1 else 0) := by
  split_ifs
  exacts [alg_103 y hg, zero_alg_of_size y hg]

private theorem section_rank_le_size {X : AnalyticLocalSection} {g : ℕ} (h : X.Pol_100 g) : X.s ≤ g :=
  le_trans (Nat.le_add_left _ _) h.card_le

private theorem one_le_of_size_bounds {X : AnalyticLocalSection} {g : ℕ} (h : X.Pol_100 g) (i : Fin X.s) : 1 ≤ g :=
  (Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne').trans (section_rank_le_size h)

private theorem derivation_mem_span_of_vanishes (expansion : arithmetic_field_extension_condition) (X : AnalyticLocalSection) {E : Derivation ℚ X.K X.K}
    (hE : ∀ x ∈ X.κ, E x = 0) : E ∈ Submodule.span X.K (Set.range X.D) := by
  rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ E hE]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private theorem linear_independent_of_dual_derivations (X : AnalyticLocalSection) : LinearIndependent X.K X.D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (fun E : Derivation ℚ X.K X.K => E (X.T i)) hc
  simpa [finset_sum_derivations_apply_1, X.dual] using h

private theorem separated_basis_of_polynomial_bounds (X : AnalyticLocalSection) {g : ℕ} (hX : X.Pol_100 g) : X.SeparatedBasisData g X.D :=
  ⟨X.vertical, linear_independent_of_dual_derivations X, fun a i => by
    rw [X.dual]
    exact algebraic_size_indicator _ (one_le_of_size_bounds hX i) _⟩

private theorem exists_spanning_matrix_decomposition (expansion : arithmetic_field_extension_condition) (X : AnalyticLocalSection) {r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (h_loc_8525 : ∀ a, ∀ x ∈ X.κ, v a x = 0) (wed_100 : LinearIndependent X.K v) :
    ∃ (μ : Type) (_ : Fintype μ) (ι : μ → Fin X.s), LinearIndependent X.K (Sum.elim v (X.D ∘ ι)) ∧
      Submodule.span X.K (Set.range (Sum.elim v (X.D ∘ ι))) = Submodule.span X.K (Set.range X.D) := by
  classical
  have hs : LinearIndepOn X.K id (Set.range v) := wed_100.linearIndepOn_id
  have hst : Set.range v ⊆ Set.range v ∪ Set.range X.D := Set.subset_union_left
  have hbt := hs.extend_subset hst
  have hvb := hs.subset_extend hst
  have denominator_mul_height_le_prod := hs.subset_span_extend hst
  have h_loc_3763 := hs.linearIndepOn_extend hst
  set b := hs.extend hst
  have hfin : (b \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range X.D)).subset (Set.sdiff_subset.trans hbt)
  have h_loc_6324 : Set.range v ∪ Set.range X.D ⊆ Submodule.span X.K (Set.range X.D) := by
    rintro _ (⟨a, rfl⟩ | ⟨l, rfl⟩)
    · exact derivation_mem_span_of_vanishes expansion X (h_loc_8525 a)
    · exact Submodule.subset_span ⟨l, rfl⟩
  let d : ↥(b \ Set.range v) → Derivation ℚ X.K X.K := fun x => x.1
  have h_loc_20489 : ∀ x : ↥(b \ Set.range v), ∃ l, X.D l = x.1 := fun x => by
    rcases hbt x.2.1 with h | h
    · exact absurd h x.2.2
    · exact h
  choose ι hι using h_loc_20489
  have h_loc_18047 : X.D ∘ ι = d := funext hι
  have hrange : b ⊆ Set.range (Sum.elim v d) := by
    intro y hy
    by_cases h : y ∈ Set.range v
    · obtain ⟨a, rfl⟩ := h
      exact ⟨.inl a, rfl⟩
    · exact ⟨.inr ⟨y, hy, h⟩, rfl⟩
  have hsub : Set.range (Sum.elim v d) ⊆ b := by
    rintro _ ⟨k | x, rfl⟩
    · exact hvb ⟨k, rfl⟩
    · exact x.2.1
  have hinj : Function.Injective (Sum.elim v d) := by
    rintro (a | x) (a' | x') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (wed_100.injective h)
    · exact absurd ⟨a, h⟩ x'.2.2
    · exact absurd ⟨a', h.symm⟩ x.2.2
    · exact congrArg _ (Subtype.ext h)
  have hli : LinearIndependent X.K (Sum.elim v d) :=
    h_loc_3763.comp (fun k => (⟨Sum.elim v d k, hsub ⟨k, rfl⟩⟩ : b)) fun k k' h => hinj (congrArg Subtype.val h)
  have hmem : ∀ k, Sum.elim v d k ∈ Submodule.span X.K (Set.range X.D) := fun k => h_loc_6324 (hbt (hsub ⟨k, rfl⟩))
  refine ⟨↥(b \ Set.range v), hfin.fintype, ι, ?_, ?_⟩ <;> rw [h_loc_18047]
  · exact hli
  · refine le_antisymm ?_ ?_
    · exact Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hmem k)
    · rw [Submodule.span_le]
      intro y hy
      exact Submodule.span_mono hrange (denominator_mul_height_le_prod (Or.inr hy))

private theorem independent_derivations_bound (expansion : arithmetic_field_extension_condition) (X : AnalyticLocalSection) {K' : Type} [Field K']
    (j : X.K →+* K') {κ : Type} [Fintype κ] [DecidableEq κ] (u : κ → Derivation ℚ X.K X.K)
    (hu : LinearIndependent X.K u) (hκ : ∀ k, ∀ x ∈ X.κ, u k x = 0)
    (hlo_136 : Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range X.D)) (g : κ → K')
    (hg : ∀ x, ∑ k, g k * j (u k x) = 0) : g = 0 := by
  have hD : ∀ l, ∃ c : κ → X.K, ∑ k, c k • u k = X.D l := fun l => by
    rw [← Submodule.mem_span_range_iff_exists_fun, hlo_136]
    exact Submodule.subset_span ⟨l, rfl⟩
  choose F hF using hD
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ k, u k = ∑ m, u k (X.T m) • X.D m := fun k =>
    expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ (u k) (hκ k)
  have key : ∀ k i, ∑ m, u k (X.T m) * F m i = if k = i then 1 else 0 := by
    intro k
    have h2 : ∑ i, (∑ m, u k (X.T m) * F m i) • u i = u k := by
      conv_rhs => rw [parabolic_lie_automorphism_exp_of_nilpotent_ad k]
      simp only [← hF, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    have h1 : ∑ i, ((∑ m, u k (X.T m) * F m i) - if k = i then 1 else 0) • u i = 0 := by
      simp [sub_smul, Finset.sum_sub_distrib, h2, ite_smul]
    intro i
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hu _ h1 i)
  funext k
  calc g k = ∑ i, g i * j (∑ m, u i (X.T m) * F m k) := by simp [key, apply_ite j]
    _ = ∑ m, (∑ i, g i * j (u i (X.T m))) * j (F m k) := by
        simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := by simp [hg]

variable {X X' : AnalyticLocalSection} (ε : AnalyticLocalSection.GermEmbedding X X')

private theorem derivation_comp_embedding (ext : FieldExtensionData.absolute_value_valuation_condition_1) (E : Derivation ℚ X'.K X'.K)
    (hE : ∀ x ∈ X'.κ, E x = 0) (x : X.K) : E (ε.j x) = ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l x) := by
  let _ : Algebra X.K X'.K := ε.j.toAlgebra
  let f : X.K →ₗ[ℚ] X'.K := E.toLinearMap.comp ε.j.toRatAlgHom.toLinearMap -
    ∑ l, E (X'.T (ε.e l)) • ε.j.toRatAlgHom.toLinearMap.comp (X.D l).toLinearMap
  have hf : ∀ y, f y = E (ε.j y) - ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l y) := fun y => by simp [f]
  let F : Derivation ℚ X.K X'.K := Derivation.mk' f fun a b => by
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hf, hf, hf, map_mul,
      Derivation.leibniz]
    have hs : ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l (a * b)) =
        ε.j a * ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l b) + ε.j b * ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [hs, smul_eq_mul, smul_eq_mul]
    ring
  have hF0 : ∀ y, F y = f y := fun y => rfl
  have hF : F = 0 := ext X.K X.κ X'.K (Fin X.s) X.T X.basis F (fun y hy => ?_) (fun i => ?_)
  · have h0 := congrArg (fun G : Derivation ℚ X.K X'.K => G x) hF
    simp only [hF0, hf, Derivation.zero_apply, sub_eq_zero] at h0
    exact h0
  · rw [hF0, hf, hE _ (ε.const y hy)]
    simp [X.vertical _ y hy]
  · rw [hF0, hf, ← ε.coord]
    simp [X.dual, apply_ite, Finset.sum_ite_eq']

private theorem deriv_embedding_apply (ext : FieldExtensionData.absolute_value_valuation_condition_1) (l : Fin X.s) (y : X.K) :
    X'.D (ε.e l) (ε.j y) = ε.j (X.D l y) := by
  rw [derivation_comp_embedding ε ext _ (X'.vertical _) y]
  simp [X'.dual]

private theorem partial_embedding_eq_zero (ext : FieldExtensionData.absolute_value_valuation_condition_1) {i : Fin X'.s} (hi : ∀ l, ε.e l ≠ i) (y : X.K) :
    X'.D i (ε.j y) = 0 := by
  rw [derivation_comp_embedding ε ext _ (X'.vertical _) y]
  exact Finset.sum_eq_zero fun m _ => by rw [X'.dual, if_neg (Ne.symm (hi m)), zero_mul]

private def lift (u : Derivation ℚ X.K X.K) : Derivation ℚ X'.K X'.K :=
  ∑ l, ε.j (u (X.T l)) • X'.D (ε.e l)

private theorem ternary_weight_decomposition (u : Derivation ℚ X.K X.K) (x : X'.K) :
    lift ε u x = ∑ l, ε.j (u (X.T l)) * X'.D (ε.e l) x := by
  simp only [lift, finset_sum_derivations_apply_1, Derivation.smul_apply, smul_eq_mul]

private theorem lift_eq_zero_on_constants (u : Derivation ℚ X.K X.K) : ∀ x ∈ X'.κ, lift ε u x = 0 := fun x hx => by
  rw [ternary_weight_decomposition]
  simp [X'.vertical _ x hx]

private theorem tensor_hom_ext_1 (expansion : arithmetic_field_extension_condition) (ext : FieldExtensionData.absolute_value_valuation_condition_1) {u : Derivation ℚ X.K X.K}
    (hu : ∀ x ∈ X.κ, u x = 0) (y : X.K) : lift ε u (ε.j y) = ε.j (u y) := by
  rw [ternary_weight_decomposition]
  simp_rw [deriv_embedding_apply ε ext]
  conv_rhs => rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i z hz => X.vertical i z hz, X.dual⟩ u hu]
  simp [map_sum]

private theorem map_linear_polynomial (u : Derivation ℚ X.K X.K) (l : Fin X.s) :
    lift ε u (X'.T (ε.e l)) = ε.j (u (X.T l)) := by
  rw [ternary_weight_decomposition]
  simp [X'.dual]

private theorem lift_apply_extra_coord (u : Derivation ℚ X.K X.K) {i : Fin X'.s} (hi : ∀ l, ε.e l ≠ i) :
    lift ε u (X'.T i) = 0 := by
  rw [ternary_weight_decomposition]
  exact Finset.sum_eq_zero fun m _ => by rw [X'.dual, if_neg (hi m), mul_zero]

private theorem mem_span_extra_partials (expansion : arithmetic_field_extension_condition) {E : Derivation ℚ X'.K X'.K}
    (hE : ∀ x ∈ X'.κ, E x = 0) (h0 : ∀ m, E (X'.T (ε.e m)) = 0) :
    E ∈ Submodule.span X'.K (Set.range fun i : {i : Fin X'.s // ∀ l, ε.e l ≠ i} => X'.D i.1) := by
  rw [expansion X'.K X'.κ X'.s X'.T X'.D X'.basis ⟨fun i x hx => X'.vertical i x hx, X'.dual⟩ E hE]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : ∃ l, ε.e l = i
  · obtain ⟨l, rfl⟩ := hi
    rw [h0, zero_smul]
    exact Submodule.zero_mem _
  · push_neg at hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)

private theorem rational_place_norm_one (w : Option Nat.Primes) : rational_place_norm w 1 = 1 := by
  cases w <;> simp [rational_place_norm]

private theorem abc_height_nonneg (x : ℚ) : 0 ≤ ht x := by
  unfold AbcStatement_1.ht
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Height.zero_le_logHeight₁ x

private theorem arithmetic_scale_of_bound_le {Y : AnalyticLocalSection} {g e e' : ℕ} {J : ℝ} (h : Y.ArithmeticScaleConditions g e J) (he : e' ≤ e) :
    Y.ArithmeticScaleConditions g e' J := by
  obtain ⟨hs, hT, ⟨blo_104, hc⟩, hgen⟩ := h
  refine ⟨hs, hT, ⟨le_trans (by exact_mod_cast he) blo_104, fun k => le_trans ?_ (hc k)⟩,
    fun f hf => hgen f (alg_111 hf he)⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (abc_height_nonneg _)

private abbrev section_comparison_space : Type := {i : Fin X'.s // ∀ l, ε.e l ≠ i}

private def extend_derivation_family_1 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) :
    Fin r ⊕ section_comparison_space ε → Derivation ℚ X'.K X'.K :=
  Sum.elim (fun a => lift ε (v a)) fun i => X'.D i.1

private def extended_derivation_family {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) {μ : Type} (ι : μ → Fin X.s) :
    (Fin r ⊕ section_comparison_space ε) ⊕ μ → Derivation ℚ X'.K X'.K :=
  Sum.elim (extend_derivation_family_1 ε v) fun b => X'.D (ε.e (ι b))

omit ε in
theorem prime_polynomial_bound_15 : absolute_value_poly_condition_of_lift := by
  intro expansion ext prime_abs_value_condition_1 G G' hGG' exists_bihomogeneous_coordinates truncated_coefficient_linear_map prime_absolute_value_condition_5 quotient X X' ε E Φ Φ' r r' g g' v v' J hgg' h_loc_24386
    h_le_6780 hΦ h_analytic_55 h_mem_1097 wed_100 hv' hP
  classical
  have hG : Num_100 G := hGG'.1
  have hlo_167 : ∀ b, G b ≤ G' b := fun b => hGG'.le (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  have hX : X.ArithmeticScaleConditions g (G g) J := arithmetic_scale_of_bound_le h_loc_24386 (hlo_167 g)
  have hX' : X'.ArithmeticScaleConditions g' (G g') J := arithmetic_scale_of_bound_le h_le_6780 (hlo_167 g')
  obtain ⟨μ, _, ι, hli, hlo_136⟩ := exists_spanning_matrix_decomposition expansion X wed_100.1 wed_100.2.1
  have h_mem_375 : ∀ k, ∀ x ∈ X.κ, Sum.elim v (X.D ∘ ι) k x = 0 := by
    rintro (a | b)
    exacts [wed_100.1 a, X.vertical _]
  have h_loc_6583 : X.SeparatedBasisData g (Sum.elim v (X.D ∘ ι)) := ⟨h_mem_375, hli, by
    rintro (a | b) i
    · exact wed_100.2.2 a i
    · show Alg_102 g X.y (X.D (ι b) (X.T i))
      rw [X.dual]
      exact algebraic_size_indicator _ (one_le_of_size_bounds hX.1 i) _⟩
  have hlm : ∀ a y, lift ε (v a) (ε.j y) = ε.j (v a y) := fun a y => tensor_hom_ext_1 ε expansion ext (wed_100.1 a) y
  have f1 : ∀ a y, extended_derivation_family ε v ι (.inl (.inl a)) (ε.j y) = ε.j (v a y) := hlm
  have f2 : ∀ (i : section_comparison_space ε) y, extended_derivation_family ε v ι (.inl (.inr i)) (ε.j y) = 0 := fun i y =>
    partial_embedding_eq_zero ε ext i.2 y
  have map_ring_bifiltration_exp_mul_exp : ∀ b y, extended_derivation_family ε v ι (.inr b) (ε.j y) = ε.j (X.D (ι b) y) := fun b y =>
    deriv_embedding_apply ε ext (ι b) y
  have h_mem_2115 : ∀ k, ∀ x ∈ X'.κ, extended_derivation_family ε v ι k x = 0 := by
    rintro ((a | i) | b)
    exacts [lift_eq_zero_on_constants ε _, X'.vertical _, X'.vertical _]
  have h_linIndep_62 : LinearIndependent X'.K (extended_derivation_family ε v ι) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hnew : ∀ i : section_comparison_space ε, c (.inl (.inr i)) = 0 := by
      intro i
      have e1 : ∀ a, extended_derivation_family ε v ι (.inl (.inl a)) (X'.T i.1) = 0 := fun a => lift_apply_extra_coord ε (v a) i.2
      have e2 : ∀ k : section_comparison_space ε, extended_derivation_family ε v ι (.inl (.inr k)) (X'.T i.1) = if k = i then 1 else 0 :=
        fun k => by
          show X'.D k.1 (X'.T i.1) = _
          rw [X'.dual]
          simp [Subtype.ext_iff]
      have spe_100 : ∀ b, extended_derivation_family ε v ι (.inr b) (X'.T i.1) = 0 := fun b => by
        show X'.D (ε.e (ι b)) (X'.T i.1) = 0
        rw [X'.dual, if_neg (i.2 (ι b))]
      have h := congrArg (fun F : Derivation ℚ X'.K X'.K => F (X'.T i.1)) hc
      simpa [finset_sum_derivations_apply_1, Fintype.sum_sum_type, e1, e2, spe_100] using h
    have h_mem_588 : (Sum.elim (fun a => c (.inl (.inl a))) fun b => c (.inr b) : Fin r ⊕ μ → X'.K) = 0 := by
      refine independent_derivations_bound expansion X ε.j _ hli h_mem_375 hlo_136 _ fun y => ?_
      have h := congrArg (fun F : Derivation ℚ X'.K X'.K => F (ε.j y)) hc
      simp only [Fintype.sum_sum_type, Derivation.add_apply, finset_sum_derivations_apply_1, Derivation.smul_apply,
        smul_eq_mul, Derivation.zero_apply] at h
      have shifted_commutator_sandwich_eq_zero : ∑ a, c (.inl (.inl a)) * extended_derivation_family ε v ι (.inl (.inl a)) (ε.j y) =
          ∑ a, c (.inl (.inl a)) * ε.j (v a y) := Finset.sum_congr rfl fun a _ => by rw [f1]
      have mul_106 : ∑ i, c (.inl (.inr i)) * extended_derivation_family ε v ι (.inl (.inr i)) (ε.j y) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [f2, mul_zero]
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∑ b, c (.inr b) * extended_derivation_family ε v ι (.inr b) (ε.j y) =
          ∑ b, c (.inr b) * ε.j (X.D (ι b) y) := Finset.sum_congr rfl fun b _ => by rw [map_ring_bifiltration_exp_mul_exp]
      rw [shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, add_zero] at h
      rw [Fintype.sum_sum_type]
      simpa using h
    rintro ((a | i) | b)
    · exact congrFun h_mem_588 (.inl a)
    · exact hnew i
    · exact congrFun h_mem_588 (.inr b)
  have h_loc_8259 : ∀ k i, Alg_102 g' X'.y (extended_derivation_family ε v ι k (X'.T i)) := by
    rintro ((a | k) | b) i
    · show Alg_102 g' X'.y (lift ε (v a) (X'.T i))
      by_cases hi : ∃ l, ε.e l = i
      · obtain ⟨l, rfl⟩ := hi
        rw [map_linear_polynomial]
        exact alg_111 (ε.size g _ (wed_100.2.2 a l)) hgg'
      · push_neg at hi
        rw [lift_apply_extra_coord ε _ hi]
        exact zero_alg_of_size _ (one_le_of_size_bounds hX'.1 i)
    · show Alg_102 g' X'.y (X'.D k.1 (X'.T i))
      rw [X'.dual]
      exact algebraic_size_indicator _ (one_le_of_size_bounds hX'.1 i) _
    · show Alg_102 g' X'.y (X'.D (ε.e (ι b)) (X'.T i))
      rw [X'.dual]
      exact algebraic_size_indicator _ (one_le_of_size_bounds hX'.1 i) _
  have h_loc_19631 : X'.SeparatedBasisData g' (extended_derivation_family ε v ι) := ⟨h_mem_2115, h_linIndep_62, h_loc_8259⟩
  have h_loc_1050 : X'.SeparatedBasisData g' (extend_derivation_family_1 ε v) :=
    ⟨fun k => h_mem_2115 (.inl k), h_linIndep_62.comp Sum.inl Sum.inl_injective, fun k => h_loc_8259 (.inl k)⟩
  have hS2 : Submodule.span X'.K (Set.range v') = Submodule.span X'.K (Set.range (extend_derivation_family_1 ε v)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨a', rfl⟩
      obtain ⟨-, c, hc⟩ := (hP (v' a')).1 (Submodule.subset_span ⟨a', rfl⟩)
      have hE : v' a' - ∑ a, c a • lift ε (v a) ∈
          Submodule.span X'.K (Set.range fun i : section_comparison_space ε => X'.D i.1) := by
        refine mem_span_extra_partials ε expansion (fun x hx => ?_) fun m => ?_
        · have hk : ∀ a, lift ε (v a) x = 0 := fun a => lift_eq_zero_on_constants ε (v a) x hx
          simp [finset_sum_derivations_apply_1, hv'.1 a' x hx, hk]
        · rw [ε.coord, Derivation.sub_apply, finset_sum_derivations_apply_1, hc]
          simp [hlm]
      have hsub : Submodule.span X'.K (Set.range fun i : section_comparison_space ε => X'.D i.1) ≤
          Submodule.span X'.K (Set.range (extend_derivation_family_1 ε v)) :=
        Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩)
      have h2 : ∑ a, c a • lift ε (v a) ∈ Submodule.span X'.K (Set.range (extend_derivation_family_1 ε v)) :=
        Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl a, rfl⟩)
      simpa using Submodule.add_mem _ (hsub hE) h2
    · rintro _ ⟨a | i, rfl⟩
      · refine (hP _).2 ⟨lift_eq_zero_on_constants ε _, fun b => if b = a then 1 else 0, fun x => ?_⟩
        show lift ε (v a) (ε.j x) = _
        rw [hlm]
        simp
      · refine (hP _).2 ⟨X'.vertical _, 0, fun x => ?_⟩
        show X'.D i.1 (ε.j x) = _
        rw [partial_embedding_eq_zero ε ext i.2]
        simp
  have root_relations : Submodule.span X'.K (Set.range (extended_derivation_family ε v ι)) = Submodule.span X'.K (Set.range X'.D) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨k, rfl⟩
      exact derivation_mem_span_of_vanishes expansion X' (h_mem_2115 k)
    · rintro _ ⟨i, rfl⟩
      by_cases hi : ∃ l, ε.e l = i
      · obtain ⟨l, rfl⟩ := hi
        have h_loc_19869 : X.D l ∈ Submodule.span X.K (Set.range (Sum.elim v (X.D ∘ ι))) := by
          rw [hlo_136]
          exact Submodule.subset_span ⟨l, rfl⟩
        obtain ⟨F, hF⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 h_loc_19869
        let up : Fin r ⊕ μ → Derivation ℚ X'.K X'.K :=
          Sum.elim (fun a => extended_derivation_family ε v ι (.inl (.inl a))) fun b => extended_derivation_family ε v ι (.inr b)
        have height_linear_forms_le : ∀ k y, up k (ε.j y) = ε.j (Sum.elim v (X.D ∘ ι) k y) := by
          rintro (a | b) y
          exacts [f1 a y, map_ring_bifiltration_exp_mul_exp b y]
        have h_mem_440 : ∀ k, ∀ x ∈ X'.κ, up k x = 0 := by
          rintro (a | b)
          exacts [h_mem_2115 (.inl (.inl a)), h_mem_2115 (.inr b)]
        have h_mem_1555 : ∀ k, up k ∈ Submodule.span X'.K (Set.range (extended_derivation_family ε v ι)) := by
          rintro (a | b)
          exacts [Submodule.subset_span ⟨.inl (.inl a), rfl⟩, Submodule.subset_span ⟨.inr b, rfl⟩]
        have hE : X'.D (ε.e l) - ∑ k, ε.j (F k) • up k ∈
            Submodule.span X'.K (Set.range fun i : section_comparison_space ε => X'.D i.1) := by
          refine mem_span_extra_partials ε expansion (fun x hx => ?_) fun m => ?_
          · have hk : ∀ k, up k x = 0 := fun k => h_mem_440 k x hx
            simp [X'.vertical _ x hx, hk]
          · rw [ε.coord, Derivation.sub_apply, deriv_embedding_apply ε ext, finset_sum_derivations_apply_1, ← hF,
              finset_sum_derivations_apply_1]
            simp [height_linear_forms_le, map_sum]
        have hsub : Submodule.span X'.K (Set.range fun i : section_comparison_space ε => X'.D i.1) ≤
            Submodule.span X'.K (Set.range (extended_derivation_family ε v ι)) :=
          Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inl (.inr i), rfl⟩)
        have h2 : ∑ k, ε.j (F k) • up k ∈ Submodule.span X'.K (Set.range (extended_derivation_family ε v ι)) :=
          Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h_mem_1555 k)
        simpa using Submodule.add_mem _ (hsub hE) h2
      · push_neg at hi
        exact Submodule.subset_span ⟨.inl (.inr ⟨i, hi⟩), rfl⟩
  obtain ⟨h_arg_7558, h_arg_9028, -, h_loc_2629⟩ := prime_absolute_value_condition_5 X E Φ g (Fin r ⊕ μ) (Sum.elim v (X.D ∘ ι)) J hX hΦ h_loc_6583
  obtain ⟨h_lt_1265, h_loc_12530, -, -⟩ := prime_absolute_value_condition_5 X E Φ g (Fin r) v J hX hΦ wed_100
  obtain ⟨h_arg_3934, h_loc_16702, -, h_arg_12293⟩ := prime_absolute_value_condition_5 X' E Φ' g' _ (extend_derivation_family_1 ε v) J hX' h_analytic_55 h_loc_1050
  obtain ⟨h_arg_967, h_loc_23604, -, h_loc_17821⟩ := prime_absolute_value_condition_5 X' E Φ' g' _ (extended_derivation_family ε v ι) J hX' h_analytic_55 h_loc_19631
  have h_loc_19744 : X.compact_chart_density_gluing E Φ X.D = X.compact_chart_density_gluing E Φ (Sum.elim v (X.D ∘ ι)) :=
    h_loc_2629 (Fin X.s) X.D (separated_basis_of_polynomial_bounds X hX.1) hlo_136.symm
  have h_loc_10699 : X'.compact_chart_density_gluing E Φ' v' = X'.compact_chart_density_gluing E Φ' (extend_derivation_family_1 ε v) := h_arg_12293 (Fin r') v' hv' hS2
  have h_loc_5856 : X'.compact_chart_density_gluing E Φ' X'.D = X'.compact_chart_density_gluing E Φ' (extended_derivation_family ε v ι) :=
    h_loc_17821 (Fin X'.s) X'.D (separated_basis_of_polynomial_bounds X' hX'.1) root_relations.symm
  have hmem : ∀ x ∈ Φ, x ∈ X.z.A ∧ X.z.val x ≠ 0 ∧ ∀ k, Sum.elim v (X.D ∘ ι) k x / x ∈ X.z.A := by
    intro x hx
    have hxs : Alg_102 g X.y x := hΦ.1.2 x hx
    have hxA : x ∈ X.z.A := hX.2.2.2 x (alg_111 hxs (hG.weight_lt_of_boundary_bound g).le)
    let B : FinitelyIndexedField := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hX.1.indep }
    have hinv : Alg_102 (G g) X.y x⁻¹ := (exists_bihomogeneous_coordinates.1 B g x x hxs hxs).2.2.2.1
    have h_loc_24839 : x⁻¹ ∈ X.z.A := hX.2.2.2 _ hinv
    have hx0 : x ≠ 0 := hΦ.2.1 x hx
    have com_102 : X.z.val x ≠ 0 := by
      intro h0
      have h1 := residue_congr_mul X.z hxA h_loc_24839
      rw [mul_inv_cancel₀ hx0, val_100, h0, zero_mul] at h1
      exact one_ne_zero h1
    refine ⟨hxA, com_102, fun k => ?_⟩
    have hk : Sum.elim v (X.D ∘ ι) k x ∈ X.z.A := hX.2.2.2 _ ((truncated_coefficient_linear_map X g _ _ hX.1 h_loc_6583).2.1 k x hxs)
    exact (val_aeval_div X.z X.isLocal hk hxA com_102).1
  set bounded_range_condition := card ↥Φ + card ↥Φ' + card (Fin r) + card (Fin r ⊕ section_comparison_space ε) + card μ with h_le_7275
  have hloc : ∀ w, X.local_derivation_bound_1 E Φ (Sum.elim v (X.D ∘ ι)) w * X'.local_derivation_bound_1 E Φ' (extend_derivation_family_1 ε v) w ≤
      etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) (G bounded_range_condition) * (X'.local_derivation_bound_1 E Φ' (extended_derivation_family ε v ι) w * X.local_derivation_bound_1 E Φ v w) := by
    intro w
    let A : ↥Φ → (Fin r ⊕ μ) → ℚ :=
      fun f => if X.parametrization_support_condition E w f then X.row (Sum.elim v (X.D ∘ ι)) f else 0
    let A' : ↥Φ' → (Fin r ⊕ section_comparison_space ε) ⊕ μ → ℚ :=
      fun f => if X'.parametrization_support_condition E w f then X'.row (extended_derivation_family ε v ι) f else 0
    let m : Fin r → Fin r ⊕ section_comparison_space ε → ℚ := fun a => Sum.elim (fun b => if a = b then 1 else 0) fun _ => 0
    have szp_100 : ∀ f : ↥Φ, X'.parametrization_support_condition E w (ε.j f) ↔ X.parametrization_support_condition E w f := fun f => by
      unfold AnalyticLocalSection.parametrization_support_condition
      rw [(ε.val f.1 (hmem f.1 f.2).1).2]
    have height_bihomogeneous_le : ∀ (f : ↥Φ) k, X'.z.val (ε.j (Sum.elim v (X.D ∘ ι) k f.1 / f.1)) =
        X.z.val (Sum.elim v (X.D ∘ ι) k f.1 / f.1) := fun f k => (ε.val _ ((hmem f.1 f.2).2.2 k)).2
    have h := quotient (↥Φ) (↥Φ') (Fin r) (Fin r ⊕ section_comparison_space ε) μ ℚ (exists_alg_closed_valuation_extension w) A A'
      (fun f => ⟨ε.j f, h_mem_1097 f f.2⟩) m (h_arg_7558 w).1 (h_arg_967 w).1 ?_ ?_
    · have e1 : (fun α => A α ∘ Sum.inl) = fun f : ↥Φ => if X.parametrization_support_condition E w f then X.row v f else 0 := by
        funext f
        simp only [A]
        split_ifs <;> rfl
      have e2 : (fun α => A' α ∘ Sum.inl) =
          fun f : ↥Φ' => if X'.parametrization_support_condition E w f then X'.row (extend_derivation_family_1 ε v) f else 0 := by
        funext f
        simp only [A']
        split_ifs <;> rfl
      rw [e1, e2] at h
      exact h
    · intro f a'
      dsimp only [A, A']
      by_cases hf : X.parametrization_support_condition E w f
      · rw [if_pos ((szp_100 f).2 hf), if_pos hf]
        rcases a' with b | i
        · have h1 := height_bihomogeneous_le f (.inl b)
          simp only [Sum.elim_inl, map_div₀] at h1
          simpa [AnalyticLocalSection.row, f1, m] using h1
        · simp [AnalyticLocalSection.row, f2, m, place_val_zero]
      · rw [if_neg (mt (szp_100 f).1 hf), if_neg hf]
        simp
    · intro f b
      dsimp only [A, A']
      by_cases hf : X.parametrization_support_condition E w f
      · rw [if_pos ((szp_100 f).2 hf), if_pos hf]
        have h1 := height_bihomogeneous_le f (.inr b)
        simp only [Sum.elim_inr, map_div₀] at h1
        simpa [AnalyticLocalSection.row, map_ring_bifiltration_exp_mul_exp] using h1
      · rw [if_neg (mt (szp_100 f).1 hf), if_neg hf]
        rfl
  obtain ⟨period_pairing_add_left_1, hsa⟩ := w_arith.V.weighted_order_bound.is_surjective_mod_prime.analytic_coefficient_growth.finite_support_log_combination (fun w => (h_arg_7558 w).1) (fun w => (h_arg_3934 w).1) h_arg_9028 h_loc_16702
  obtain ⟨hfa', h_le_7684⟩ := w_arith.V.weighted_order_bound.is_surjective_mod_prime.analytic_coefficient_growth.finite_support_log_combination (fun w => (h_arg_967 w).1) (fun w => (h_lt_1265 w).1) h_loc_23604 h_loc_12530
  have hsum := prime_abs_value_condition_1
    (fun w => X.local_derivation_bound_1 E Φ (Sum.elim v (X.D ∘ ι)) w * X'.local_derivation_bound_1 E Φ' (extend_derivation_family_1 ε v) w)
    (fun w => X'.local_derivation_bound_1 E Φ' (extended_derivation_family ε v ι) w * X.local_derivation_bound_1 E Φ v w) 0 (G bounded_range_condition) 0 1 one_ne_zero period_pairing_add_left_1 hfa'
    fun w => ⟨mul_pos (h_arg_7558 w).1 (h_arg_3934 w).1, mul_pos (h_arg_967 w).1 (h_lt_1265 w).1, by
      rw [rational_place_norm_one, one_mul, pow_zero, mul_one]
      exact hloc w⟩
  have key : X.compact_chart_density_gluing E Φ (Sum.elim v (X.D ∘ ι)) + X'.compact_chart_density_gluing E Φ' (extend_derivation_family_1 ε v) ≤
      X'.compact_chart_density_gluing E Φ' (extended_derivation_family ε v ι) + X.compact_chart_density_gluing E Φ v + G bounded_range_condition := by
    rw [hsa, h_le_7684] at hsum
    simp only [Nat.cast_zero, zero_mul, add_zero] at hsum
    exact hsum
  have h_loc_24300 := (truncated_coefficient_linear_map X g _ _ hX.1 h_loc_6583).1
  have h_le_1181 := (truncated_coefficient_linear_map X' g' _ _ hX'.1 h_loc_1050).1
  have hs := section_rank_le_size hX.1
  have hs' := section_rank_le_size hX'.1
  have h_cont_19 : card ↥Φ ≤ g := by rw [Fintype.card_coe]; exact hΦ.1.1
  have h_le_3924 : card ↥Φ' ≤ g' := by rw [Fintype.card_coe]; exact h_analytic_55.1.1
  rw [Fintype.card_sum, Fintype.card_fin] at h_loc_24300
  have h_le_6503 : bounded_range_condition ≤ 4 * g' := by
    rw [h_le_7275, Fintype.card_fin]
    omega
  have hN : (G bounded_range_condition : ℝ) ≤ G' g' := by
    have h4 : 4 * g' ≤ G^[3] g' :=
      hG.mat_101 (by have := hG.thousand_le_majorant g'; omega) (hG.le_iterate_of_growth 2 g')
    have h5 : G bounded_range_condition ≤ G^[4] g' := (hG.1 h_le_6503).trans (hG.apply_le_iterate_succ h4)
    exact_mod_cast hGG'.le h5 (by norm_num)
  show X.compact_chart_density_gluing E Φ X.D - X.compact_chart_density_gluing E Φ v ≤ X'.compact_chart_density_gluing E Φ' X'.D - X'.compact_chart_density_gluing E Φ' v' + G' g'
  rw [h_loc_19744, h_loc_5856, h_loc_10699]
  linarith

end w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
