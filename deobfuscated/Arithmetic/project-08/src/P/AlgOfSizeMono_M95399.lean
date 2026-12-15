module

public import P.DerivationExtensionCriterion_M12791
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
open w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
open Fintype (card)

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    Alg_102 g y (0 : K) := by
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · simp [MvPolynomial.support_X]
    exact Nat.one_le_two_pow

private theorem le_lift_of_le_iterate {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g ≤ G' g ∧ G g ≤ G' g ∧ G (G g) ≤ G' g :=
  ⟨(hG.1.le_iterate_of_growth 99 g).trans (hG.2 g),
    (hG.1.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl).trans (hG.2 g),
    (hG.1.iterate_le_size_add_mul (i := 2) (by norm_num) le_rfl).trans (hG.2 g)⟩

private theorem sum_smul_derivation_apply_1 {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (v : ι → Derivation ℚ K K) (x : K) : (∑ a ∈ s, c a • v a) x = ∑ a ∈ s, c a * v a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

variable (X : AnalyticLocalSection)

private abbrev reconstruction_field (g : ℕ) (hS : X.Pol_100 g) : FinitelyIndexedField :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hS.indep }

private theorem derivation_eq_zero_of_coords (hV : arithmetic_field_extension_condition) (d : Derivation ℚ X.K X.K)
    (hκ : ∀ x ∈ X.κ, d x = 0) (hT : ∀ i, d (X.T i) = 0) : d = 0 := by
  rw [hV X.K X.κ X.s X.T X.D X.basis ⟨fun i => X.vertical i, X.dual⟩ d hκ]
  simp [hT]

private theorem sum_derivations_vanish (w : Fin X.s → X.K) : ∀ x ∈ X.κ, (∑ j, w j • X.D j) x = 0 := by
  intro x hx
  rw [sum_smul_derivation_apply_1]
  simp [X.vertical _ x hx]

private theorem sum_smul_derivation_apply_coord (w : Fin X.s → X.K) (i : Fin X.s) : (∑ j, w j • X.D j) (X.T i) = w i := by
  rw [sum_smul_derivation_apply_1]
  simp [X.dual]

private theorem local_approximation_of_place_bounds (hV : arithmetic_field_extension_condition) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (wed_100 : LinearIndependent X.K v) (c : κ → X.K)
    (hc : ∀ i, ∑ a, c a * v a (X.T i) = 0) : c = 0 := by
  have h0 : ∑ a, c a • v a = 0 := derivation_eq_zero_of_coords X hV _
    (fun x hx => by rw [sum_smul_derivation_apply_1]; simp [hκ _ x hx]) (fun i => by rw [sum_smul_derivation_apply_1]; exact hc i)
  funext a
  exact Fintype.linearIndependent_iff.1 wed_100 c h0 a

private theorem elliptic_relation_descent (hV : arithmetic_field_extension_condition) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (wed_100 : LinearIndependent X.K v) : card κ ≤ X.s := by
  let L : Derivation ℚ X.K X.K →ₗ[X.K] (Fin X.s → X.K) :=
    { toFun := fun d i => d (X.T i)
      map_add' := fun d e => by ext i; simp
      map_smul' := fun c d => by ext i; simp }
  have hL : LinearIndependent X.K (L ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := local_approximation_of_place_bounds X hV v hκ wed_100 c (fun i => by
      have := congrFun hc i
      simpa [L, Finset.sum_apply] using this)
    exact fun a => congrFun h a
  simpa using hL.fintype_card_le_finrank

private theorem algebraic_size_derivation_bound {G : ℕ → ℕ} (hL : Pol_100.EquivariantRadialContraction G) {g : ℕ} (hS : X.Pol_100 g) {κ : Type}
    (v : κ → Derivation ℚ X.K X.K) (hme_109 : X.SeparatedBasisData g v) (a : κ) (f : X.K) (hf : Alg_102 g X.y f) :
    Alg_102 (G g) X.y (v a f) := by
  have hS' : w_arith.V.EffectiveForm_1.Field.Sized_1 g X.toFieldWithFinitelyGeneratedSubfield X.y X.c X.w := hS
  have hcard := hS'.card_le
  have h1 : card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  refine hL.2.2.2.2.2.2.2.1 (reconstruction_field X g hS) g (v a) f ⟨h1, h1, ?_⟩ hf
  rintro (k | i)
  · have hmem : X.c (X.j k) ∈ X.κ := by
      rw [hS'.base]
      exact IntermediateField.subset_adjoin ℚ _ ⟨_, rfl⟩
    show Alg_102 g X.y (v a (X.c (X.j k)))
    rw [hme_109.1 a _ hmem]
    have : 0 < card (Fin X.m ⊕ Fin X.s) := Fintype.card_pos_iff.2 ⟨.inl k⟩
    exact zero_alg_of_size _ (by omega)
  · exact hme_109.2.2 a i

private theorem polynomial_evaluation_size_bound {G : ℕ → ℕ} (hV : arithmetic_field_extension_condition) (hC : Pol_100.linear_system_solution_quot_size_bound G) {g : ℕ} (hS : X.Pol_100 g)
    {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K) (hme_109 : X.SeparatedBasisData g v) (c : κ → X.K)
    (hc : ∀ i, Alg_102 g X.y ((∑ a, c a • v a) (X.T i))) (a : κ) : Alg_102 (G g) X.y (c a) := by
  have hS' : w_arith.V.EffectiveForm_1.Field.Sized_1 g X.toFieldWithFinitelyGeneratedSubfield X.y X.c X.w := hS
  have hsg : X.s ≤ g := by have := hS'.card_le; omega
  have hle : card κ ≤ g := (elliptic_relation_descent X hV v hme_109.1 hme_109.2.1).trans hsg
  obtain ⟨c', hc', heq⟩ := hC (reconstruction_field X g hS) g ⊤ (Fin X.s) κ (fun i a => v a (X.T i))
    (fun i => (∑ a, c a • v a) (X.T i)) hle
    (fun i => ⟨⟨IntermediateField.mem_top, hc i⟩, fun a => ⟨IntermediateField.mem_top, hme_109.2.2 a i⟩⟩)
    ⟨c, fun i => by rw [sum_smul_derivation_apply_1]; simp only [mul_comm]⟩
  have h : c - c' = 0 := local_approximation_of_place_bounds X hV v hme_109.1 hme_109.2.1 _ (fun i => by
    have h := heq i
    rw [sum_smul_derivation_apply_1] at h
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← h]
    simp only [mul_comm])
  rw [sub_eq_zero.1 h]
  exact (hc' a).2

private theorem exists_independent_coordinate_set {K μ : Type} [Field K] {s : ℕ} (A : μ → Fin s → K) :
    ∃ F : Finset (Fin s), (∀ t : Fin s → K, ∃ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) ∧
      ∀ f ∈ F, x f = t f) ∧
      ∀ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) → (∀ f ∈ F, x f = 0) → x = 0 := by
  classical
  let P : Finset (Fin s) → Prop := fun F => ∀ t : Fin s → K, ∃ x : Fin s → K,
    (∀ m, ∑ i, A m i * x i = 0) ∧ ∀ f ∈ F, x f = t f
  have hP0 : P ∅ := fun t => ⟨0, fun m => by simp, by simp⟩
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP0⟩⟩
  have h_loc_22416 : P F := (Finset.mem_filter.1 hF).2
  refine ⟨F, h_loc_22416, fun x hx h0 => ?_⟩
  by_contra eva_108
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact eva_108 (funext h)
  have h_loc_24406 : i ∉ F := fun h => hi (h0 i h)
  have hPi : P (insert i F) := by
    intro t
    obtain ⟨w, hw, h_loc_15996⟩ := h_loc_22416 t
    refine ⟨w + ((t i - w i) / x i) • x, fun m => ?_, fun f hf => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hw m, zero_add]
      simp_rw [mul_left_comm (A m _)]
      rw [← Finset.mul_sum, hx m, mul_zero]
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hi]
        ring
      · simp [h_loc_15996 f hf, h0 f hf]
  have := hmax (insert i F) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hPi⟩)
  rw [Finset.card_insert_of_notMem h_loc_24406] at this
  omega

private theorem independent_derivation_criterion {G G' : ℕ → ℕ} (hV : arithmetic_field_extension_condition) (hG : Lift G G') (hL : Pol_100.EquivariantRadialContraction G)
    (hC : Pol_100.linear_system_solution_quot_size_bound G) {g : ℕ} (hS : X.Pol_100 g) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (hme_109 : X.SeparatedBasisData g v) (μ : Type) (A : μ → Fin X.s → X.K) (hA : ∀ m i, Alg_102 g X.y (A m i))
    (h_lt_65 : ∀ m a, ∑ i, A m i * v a (X.T i) = 0) :
    ∃ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K), X.SeparatedBasisData (G' g) (Sum.elim v u) ∧
      ∀ d : Derivation ℚ X.K X.K, d ∈ Submodule.span X.K (Set.range (Sum.elim v u)) ↔
        (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0 := by
  classical
  have hS' : w_arith.V.EffectiveForm_1.Field.Sized_1 g X.toFieldWithFinitelyGeneratedSubfield X.y X.c X.w := hS
  have hsg : X.s ≤ g := by have := hS'.card_le; omega
  obtain ⟨continuous_matrix_eq, differential_eq, lift_compatibility_1⟩ := le_lift_of_le_iterate hG g
  have h_le_7478 : g ≤ G g := (hG.1.weight_lt_of_boundary_bound g).le
  obtain ⟨F, hsurj, hinj⟩ := exists_independent_coordinate_set A
  have hw : ∀ f : F, ∃ w : Fin X.s → X.K, (∀ j, Alg_102 (G (G g)) X.y (w j)) ∧
      (∀ m, ∑ i, A m i * w i = 0) ∧ ∀ f' : F, w f' = if f' = f then 1 else 0 := by
    intro f
    have hT := hS'.size.2.2 (f : Fin X.s)
    have hint := (hL.1 (reconstruction_field X g hS) g _ _ hT hT).2.2.2.2.2
    have h0 : Alg_102 (G g) X.y (0 : X.K) := by simpa using hint 0 (by simp)
    have h1 : Alg_102 (G g) X.y (1 : X.K) := by simpa using hint 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    obtain ⟨x, hx, hxF⟩ := hsurj (fun i => if i = (f : Fin X.s) then 1 else 0)
    obtain ⟨c, hc, h_loc_5494⟩ := hC (reconstruction_field X g hS) (G g) ⊤ (μ ⊕ F) (Fin X.s)
      (Sum.elim A fun f' i => if i = (f' : Fin X.s) then 1 else 0)
      (Sum.elim 0 fun f' => if f' = f then 1 else 0)
      (by simp only [Fintype.card_fin]; omega)
      (by
        rintro (m | f')
        · exact ⟨⟨IntermediateField.mem_top, h0⟩,
            fun j => ⟨IntermediateField.mem_top, alg_111 h_le_7478 (hA m j)⟩⟩
        · refine ⟨⟨IntermediateField.mem_top, ?_⟩, fun j => ⟨IntermediateField.mem_top, ?_⟩⟩ <;>
            dsimp only [Sum.elim_inr] <;> split_ifs <;> assumption)
      ⟨x, by
        rintro (m | f')
        · simpa using hx m
        · simp [hxF _ f'.2]⟩
    exact ⟨c, fun j => (hc j).2, fun m => by simpa using h_loc_5494 (.inl m),
      fun f' => by simpa using h_loc_5494 (.inr f')⟩
  choose w h_loc_17994 h_loc_7434 h_loc_15996 using hw
  let U : F → Derivation ℚ X.K X.K := fun f => ∑ j, w f j • X.D j
  have h_mem_171 : ∀ f, ∀ x ∈ X.κ, U f x = 0 := fun f => sum_derivations_vanish X (w f)
  have hUT : ∀ f i, U f (X.T i) = w f i := fun f => sum_smul_derivation_apply_coord X (w f)
  let Q : Submodule X.K (Derivation ℚ X.K X.K) :=
    { carrier := {d | (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0}
      add_mem' := by
        rintro d e ⟨exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩ ⟨he1, intertwine_transformed_operator⟩
        refine ⟨fun x hx => by simp [exists_normalized_moment_derivative x hx, he1 x hx], fun m => ?_⟩
        simp only [Derivation.add_apply, mul_add, Finset.sum_add_distrib, has_deriv_at_linear_mul_difference m, intertwine_transformed_operator m, add_zero]
      zero_mem' := ⟨fun x _ => by simp, fun m => by simp⟩
      smul_mem' := by
        rintro c d ⟨exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩
        refine ⟨fun x hx => by simp [exists_normalized_moment_derivative x hx], fun m => ?_⟩
        simp only [Derivation.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (A m _)]
        rw [← Finset.mul_sum, has_deriv_at_linear_mul_difference m, mul_zero] }
  let t₀ : Set (Derivation ℚ X.K X.K) := Set.range v ∪ Set.range U
  have h_subset_107 : t₀ ⊆ Q := by
    rintro d (⟨a, rfl⟩ | ⟨f, rfl⟩)
    · exact ⟨hme_109.1 a, fun m => h_lt_65 m a⟩
    · exact ⟨h_mem_171 f, fun m => by simp only [hUT]; exact h_loc_7434 f m⟩
  have h_mem_1412 : ∀ d ∈ t₀, ∀ i, Alg_102 (G' g) X.y (d (X.T i)) := by
    rintro d (⟨a, rfl⟩ | ⟨f, rfl⟩) i
    · exact alg_111 continuous_matrix_eq (hme_109.2.2 a i)
    · rw [hUT]
      exact alg_111 lift_compatibility_1 (h_loc_17994 f i)
  have h_inj_71 : Function.Injective v := hme_109.2.1.injective
  obtain ⟨b, hbt, qua_113, denominator_mul_height_le_prod, hb⟩ := exists_linearIndepOn_id_extension
    ((linearIndepOn_id_range_iff h_inj_71).2 hme_109.2.1) (Set.subset_union_left : Set.range v ⊆ t₀)
  have hfin : (b \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range U)).subset (Set.sdiff_subset.trans hbt)
  let e := hfin.toFinset.equivFin.symm
  let u : Fin hfin.toFinset.card → Derivation ℚ X.K X.K := fun k => (e k : Derivation ℚ X.K X.K)
  have hu : ∀ k, u k ∈ b \ Set.range v := fun k => hfin.mem_toFinset.1 (e k).2
  have h_inj_178 : Function.Injective u := fun k l h => e.injective (Subtype.ext h)
  have hrange : Set.range (Sum.elim v u) = b := by
    rw [Set.Sum.elim_range]
    have : Set.range u = b \ Set.range v := by
      ext d
      constructor
      · rintro ⟨k, rfl⟩
        exact hu k
      · intro hd
        exact ⟨e.symm ⟨d, hfin.mem_toFinset.2 hd⟩, by simp [u]⟩
    rw [this, Set.union_sdiff_cancel qua_113]
  have h_inj_67 : Function.Injective (Sum.elim v u) :=
    h_inj_71.sumElim h_inj_178 (fun a k h => (hu k).2 ⟨a, h⟩)
  have hli : LinearIndependent X.K (Sum.elim v u) := (linearIndepOn_id_range_iff h_inj_67).1 (by rw [hrange]; exact hb)
  have hlo_136 : Submodule.span X.K (Set.range (Sum.elim v u)) = Submodule.span X.K t₀ := by
    rw [hrange]
    exact le_antisymm (Submodule.span_mono hbt) (Submodule.span_le.2 denominator_mul_height_le_prod)
  have hmem : ∀ a, Sum.elim v u a ∈ t₀ := fun a => hbt (hrange.subset (Set.mem_range_self a))
  refine ⟨_, u, ⟨fun a x hx => (h_subset_107 (hmem a)).1 x hx, hli, fun a i => h_mem_1412 _ (hmem a) i⟩, fun d => ?_⟩
  rw [hlo_136]
  constructor
  · intro hd
    exact Submodule.span_le.2 h_subset_107 hd
  · rintro ⟨exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : d = ∑ f : F, d (X.T f) • U f := by
      rw [← sub_eq_zero]
      have hy := hinj (fun i => (d - ∑ f : F, d (X.T f) • U f) (X.T i)) (fun m => ?_) (fun f hf => ?_)
      · refine derivation_eq_zero_of_coords X hV _ (fun x hx => ?_) (fun i => congrFun hy i)
        simp [exists_normalized_moment_derivative x hx, h_mem_171 _ x hx]
      · simp only [Derivation.sub_apply, sum_smul_derivation_apply_1, hUT, mul_sub, Finset.sum_sub_distrib, has_deriv_at_linear_mul_difference m,
          zero_sub, neg_eq_zero]
        simp_rw [Finset.mul_sum, mul_left_comm (A m _)]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, h_loc_7434 _ m, mul_zero, Finset.sum_const_zero]
      · have h := fun f' : F => h_loc_15996 f' ⟨f, hf⟩
        simp only at h
        simp [hUT, h]
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨f, rfl⟩))

theorem prime_extension_estimate_of_polynomials : local_prime_condition_2 := by
  intro hV G G' hG hL hC X g κ _ v hS hme_109
  exact ⟨elliptic_relation_descent X hV v hme_109.1 hme_109.2.1,
    fun a f hf => alg_111 (le_lift_of_le_iterate hG g).2.1 (algebraic_size_derivation_bound X hL hS v hme_109 a f hf),
    fun c hc a => alg_111 (le_lift_of_le_iterate hG g).2.1 (polynomial_evaluation_size_bound X hV hC hS v hme_109 c hc a),
    fun μ A hA h_lt_65 => independent_derivation_criterion X hV hG hL hC hS v hme_109 μ A hA h_lt_65⟩

end w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
