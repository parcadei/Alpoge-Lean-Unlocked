import P.ExistsRightInverseMinorBound_M08591
import P.ArithmeticAction_M12807
set_option autoImplicit false

namespace AlgebraicCoordinates_1.C
open E291425 MvPolynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K]
abbrev padic_matrix_set_transform (K : Type) [Field K] : Type := AlgebraicClosure K
def up {ι : Type} (x : ι → K) : ι → padic_matrix_set_transform K := fun i => algebraMap K _ (x i)
def CompatibleLevelOperators (P : WittCoordinateLift (padic_matrix_set_transform K) 2) (σ : padic_matrix_set_transform K ≃ₐ[K] padic_matrix_set_transform K) (τ : P.Φ →+* P.Φ) : Prop :=
  (∀ a, τ (algebraMap (padic_matrix_set_transform K) P.Φ a) = algebraMap (padic_matrix_set_transform K) P.Φ (σ a)) ∧ ∀ j, τ (P.y j) = P.y j
def HasBoundedRelationComplexity (P : WittCoordinateLift (padic_matrix_set_transform K) 2) : Prop := ∀ σ, ∃ τ, CompatibleLevelOperators P σ τ
def bou_100 (P : WittCoordinateLift (padic_matrix_set_transform K) 2) (v : Place_1 (padic_matrix_set_transform K) P.Φ) : Prop := ∀ σ τ, CompatibleLevelOperators P σ τ → ∀ u, v.valuation_pow_degree_le_of_total_degree_le (τ u) = v.valuation_pow_degree_le_of_total_degree_le u
def WeightedAutomorphyFactor (P : WittCoordinateLift (padic_matrix_set_transform K) 2) (O : Place_1 (padic_matrix_set_transform K) P.Φ) (x : P.Φ) : Prop := MinimalPole O x ∧ ∀ σ τ, CompatibleLevelOperators P σ τ → τ x = x
def Val (P : WittCoordinateLift (padic_matrix_set_transform K) 2) (x : P.Φ) (v : Place_1 (padic_matrix_set_transform K) P.Φ) (c : K) : Prop :=
  v.domain_vector_condition (x - algebraMap (padic_matrix_set_transform K) P.Φ (algebraMap K _ c)) 1
variable {P P' : WittCoordinateLift (padic_matrix_set_transform K) 2} {σ : padic_matrix_set_transform K ≃ₐ[K] padic_matrix_set_transform K} {τ : P.Φ →+* P.Φ} {v O : Place_1 (padic_matrix_set_transform K) P.Φ} {x : P.Φ}

section
omit [CharZero K]
theorem mem_of_contains_generators (S : Subfield P.Φ) (h1 : ∀ a, algebraMap (padic_matrix_set_transform K) P.Φ a ∈ S) (h2 : ∀ j, P.y j ∈ S) (u : P.Φ) : u ∈ S :=
  (IntermediateField.adjoin_le_iff (T := S.toIntermediateField h1)).2 (Set.range_subset_iff.2 h2) (P.gen.ge trivial)
theorem CompatibleLevelOperators.surjective_aeval_of_presentation_equiv (h : CompatibleLevelOperators P σ τ) : Function.Surjective τ :=
  mem_of_contains_generators τ.fieldRange (fun a => ⟨_, (h.1 _).trans (congrArg _ (σ.apply_symm_apply a))⟩) fun j => ⟨_, h.2 j⟩
def CompatibleLevelOperators.exi_101 (h : CompatibleLevelOperators P σ τ) (v : Place_1 (padic_matrix_set_transform K) P.Φ) : Place_1 (padic_matrix_set_transform K) P.Φ :=
  ⟨v.val.comap τ, v.surj.comp h.surjective_aeval_of_presentation_equiv, fun c hc => (congrArg v.val (h.1 c)).trans (v.const _ ((map_ne_zero σ).2 hc))⟩
theorem bou_100.finrank_le_sum_local_contributions (h : bou_100 P v) (t : CompatibleLevelOperators P σ τ) (u : P.Φ) (n : ℤ) : v.domain_vector_condition (τ u) n ↔ v.domain_vector_condition u n := by
  rw [v.order_condition_iff_div_uniformizer, v.order_condition_iff_div_uniformizer, h σ τ t, map_eq_zero]
theorem CompatibleLevelOperators.aeval (h : CompatibleLevelOperators P σ τ) (F : MvPolynomial (Fin 3) K) :
    τ (aeval P.y (map (algebraMap K (padic_matrix_set_transform K)) F)) = aeval P.y (map (algebraMap K (padic_matrix_set_transform K)) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [map_C, aeval_C, h.1, σ.commutes]
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a => simp only [map_mul, map_X, aeval_X, a, h.2]
theorem fixed_of_padic_approximation {p : Fin 3 → K} (h : v.valuation_tuple_compatibility P.y (up p)) (u : ∀ w : Place_1 (padic_matrix_set_transform K) P.Φ, w.valuation_tuple_compatibility P.y (up p) → w = v) :
    bou_100 P v := fun σ τ t a => by
  obtain ⟨h0, c, hc⟩ := h
  obtain ⟨c, rfl⟩ := t.surjective_aeval_of_presentation_equiv c
  refine congrArg (Place_1.valuation_pow_degree_le_of_total_degree_le · a) (u (t.exi_101 v) ⟨h0, c, fun i => ?_⟩)
  change v.domain_vector_condition (τ _) 1
  rw [map_sub, map_mul, t.1, t.2, up, σ.commutes]
  exact hc i
theorem frame_reciprocal_identity {c c' : padic_matrix_set_transform K} (h : v.domain_vector_condition (x - algebraMap _ P.Φ c) 1) (h' : v.domain_vector_condition (x - algebraMap _ P.Φ c') 1) : c = c' := by
  have h1 := h'.fg_adjoin_and_is_transcendence_basis h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.constant_domain_iff_zero, sub_eq_zero] at h1
end

theorem bounded_complexity_of_valuation_tuples {ι : Type} (t : Finset ι) (p : ι → Fin 3 → K) (ht : P.e * P.e < t.card)
    (hx : ∀ i j, ∀ c : padic_matrix_set_transform K, up (p i) = c • up (p j) → i = j)
    (h : ∀ j ∈ t, ∃ v : Place_1 (padic_matrix_set_transform K) P.Φ, v.valuation_tuple_compatibility P.y (up (p j))) : HasBoundedRelationComplexity P := fun σ => by
  obtain ⟨τ, a, b⟩ := hom P ((algebraMap _ P.Φ).comp (σ : padic_matrix_set_transform K →+* padic_matrix_set_transform K)) P.y (by
    rw [← eval₂_map]
    refine projective_zero_count_bound P (P.singular_etale_chart_holds.2.map _) t _ ht hx fun j hj => ⟨?_, h j hj⟩
    obtain ⟨v, wed_100⟩ := h j hj
    have h1 := (wed_100.pullback_place_iff P.singular_etale_chart_holds.2).1 ((Place_1.pullback_place_iff P.singular_etale_chart_holds.2).2 (by
      rw [(P.laurent_aeval_eq_zero_iff P.singular_etale_chart_holds.2).2 dvd_rfl]; exact v.local_rank_bound_of_over _))
    have h2 := MvPolynomial.map_eval (σ : padic_matrix_set_transform K →+* padic_matrix_set_transform K) (up (p j)) P.H
    rw [h1, map_zero, show (σ : padic_matrix_set_transform K →+* padic_matrix_set_transform K) ∘ up (p j) = up (p j) from funext fun i => σ.commutes _] at h2
    exact h2.symm) fun c x => not_mem_range_of_order_neg P c fun j => σ (x j)
  exact ⟨τ, a, fun j => by rw [b, P.one, inv_one, one_mul]⟩

theorem exists_bounded_automorphy_factor (hO : bou_100 P O) (h : MinimalPole O x) {m : ℕ} (hm : -(m : ℤ) ≤ O.valuation_pow_degree_le_of_total_degree_le x) (S : Finset (Place_1 (padic_matrix_set_transform K) P.Φ))
    (hS : O ∉ S) (hn : m * 1 < S.card) (hF : ∀ v ∈ S, bou_100 P v) : ∃ x', WeightedAutomorphyFactor P O x' ∧ -(m : ℤ) ≤ O.valuation_pow_degree_le_of_total_degree_le x' := by
  obtain ⟨V, h1, h2⟩ := h.homogeneous_mem_span_of_degree_gt hm S hS hn
  obtain ⟨c₀, a₀, c₁, a₁, ne⟩ := Finset.one_lt_card.1 h1
  obtain ⟨v₀, b₀, e₀⟩ := h2 c₀ a₀
  obtain ⟨v₁, b₁, e₁⟩ := h2 c₁ a₁
  have d := sub_ne_zero.2 ne.symm
  obtain ⟨h3, h4⟩ := h.vanishing_of_homogeneous_saturation (inv_ne_zero d) (-((c₁ - c₀)⁻¹ * c₀))
  have ev : ∀ {v : Place_1 (padic_matrix_set_transform K) P.Φ} {x : P.Φ} {c : padic_matrix_set_transform K} (α β : padic_matrix_set_transform K), v.domain_vector_condition (x - algebraMap _ P.Φ c) 1 →
      v.domain_vector_condition (α • x + algebraMap _ P.Φ β - algebraMap _ P.Φ (α * c + β)) 1 := fun α β e => by
    convert e.smul α using 1
    simp only [Algebra.smul_def, map_add, map_mul]
    ring
  have f₀ := ev (c₁ - c₀)⁻¹ (-((c₁ - c₀)⁻¹ * c₀)) e₀
  have f₁ := ev (c₁ - c₀)⁻¹ (-((c₁ - c₀)⁻¹ * c₀)) e₁
  rw [add_neg_cancel] at f₀
  rw [← sub_eq_add_neg (_ * c₁), ← mul_sub, inv_mul_cancel₀ d] at f₁
  refine ⟨_, ⟨h3, fun σ τ t => ?_⟩, h4.symm ▸ hm⟩
  generalize (c₁ - c₀)⁻¹ • x + algebraMap _ P.Φ (-((c₁ - c₀)⁻¹ * c₀)) = y at h3 f₀ f₁
  obtain ⟨α, β, e⟩ := h3.polynomial_expression_bound_map_of_monomials (a := τ y) (fun v wed_100 => h3.reg (t.exi_101 v) fun e => wed_100 (Place_1.eq_of_le_of_coatom fun u hu => by
    obtain ⟨u, rfl⟩ := t.surjective_aeval_of_presentation_equiv u
    rw [hO.finrank_le_sum_local_contributions t, ← e]
    exact hu)) (hO σ τ t y).ge
  have g₀ := ((hF _ b₀).finrank_le_sum_local_contributions t _ _).2 f₀
  have g₁ := ((hF _ b₁).finrank_le_sum_local_contributions t _ _).2 f₁
  rw [map_sub, t.1, e] at g₀ g₁
  have k₀ := frame_reciprocal_identity g₀ (ev α β f₀)
  have k₁ := frame_reciprocal_identity g₁ (ev α β f₁)
  rw [map_zero, mul_zero, zero_add] at k₀
  rw [map_one, mul_one, ← k₀, add_zero] at k₁
  rw [e, ← k₀, ← k₁, one_smul, map_zero, add_zero]

theorem WeightedAutomorphyFactor.val (h : WeightedAutomorphyFactor P O x) (d : HasBoundedRelationComplexity P) (wed_100 : bou_100 P v) {c : padic_matrix_set_transform K} (e : v.domain_vector_condition (x - algebraMap _ P.Φ c) 1) :
    ∃ a, algebraMap K _ a = c := (InfiniteGalois.mem_range_algebraMap_iff_fixed c).2 fun σ => by
  obtain ⟨τ, t⟩ := d σ
  have h1 := (wed_100.finrank_le_sum_local_contributions t _ _).2 e
  rw [map_sub, t.1, h.2 σ τ t] at h1
  exact frame_reciprocal_identity h1 e

variable {f : E291425.DifferentialLieComparison (padic_matrix_set_transform K) 2} (hf : ∀ i, ∃ F, f.F i = map (algebraMap K (padic_matrix_set_transform K)) F) (o : Over f P' P)
include hf
omit [CharZero K] in
theorem commute_local_parameter_pow {τ' : P'.Φ →+* P'.Φ} (t' : CompatibleLevelOperators P' σ τ') (t : CompatibleLevelOperators P σ τ) (u : P.Φ) : τ' (o.φ u) = o.φ (τ u) := by
  have h1 : ∀ i, τ' (f.cont_diff_at_complex_linear_apply P'.y i) = f.cont_diff_at_complex_linear_apply P'.y i := fun i => by
    obtain ⟨F, e⟩ := hf i
    rw [E291425.DifferentialLieComparison.cont_diff_at_complex_linear_apply, e]
    exact t'.aeval F
  have h2 := eq_inv_of_mul_eq_one_left ((o.eq P.b).symm.trans (by rw [P.one, map_one]))
  refine mem_of_contains_generators (RingHom.eqLocusField (τ'.comp o.φ) ((o.φ : P.Φ →+* P'.Φ).comp τ)) (fun a => ?_) (fun j => ?_) u
  · change τ' (o.φ _) = o.φ (τ _)
    rw [t.1, o.φ.commutes, o.φ.commutes, t'.1]
  · change τ' (o.φ _) = o.φ (τ _)
    rw [t.2, o.eq, h2, map_mul, map_inv₀, h1, h1]
theorem bou_100.exists_residue_specialization (d : HasBoundedRelationComplexity P') {w : Place_1 (padic_matrix_set_transform K) P'.Φ} (h : bou_100 P' w) : bou_100 P (exists_residue_specialization o.φ w) := fun σ τ t u => by
  obtain ⟨τ', t'⟩ := d σ
  have h1 := h σ τ' t' (o.φ u)
  rw [commute_local_parameter_pow hf o t' t, subgroup_invariant_map_injective, subgroup_invariant_map_injective] at h1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (place_index_pos _ _).ne') h1

theorem exists_bounded_degree_map (d' : HasBoundedRelationComplexity P') (d : HasBoundedRelationComplexity P) {O : Place_1 (padic_matrix_set_transform K) P'.Φ} {x : P'.Φ} {z : P.Φ} (h : WeightedAutomorphyFactor P' O x)
    (h' : WeightedAutomorphyFactor P (exists_residue_specialization o.φ O) z) (le : (exists_residue_specialization o.φ O).valuation_pow_degree_le_of_total_degree_le z ≤ O.valuation_pow_degree_le_of_total_degree_le x) : ∃ (m : ℕ) (ψ : DifferentialLieComparison K 1 m), 0 < m ∧ m ≤ exi_111 o.φ ∧
      (m = 1 → exi_111 o.φ = 1) ∧ aeval ![x, 1] (map (algebraMap K (padic_matrix_set_transform K)) (ψ.F 0)) =
        aeval ![x, 1] (map (algebraMap K (padic_matrix_set_transform K)) (ψ.F 1)) * o.φ z ∧ ∀ w (c c' : K), Val P' x w c → Val P z (exists_residue_specialization o.φ w) c' →
        ∃ a : K, a ≠ 0 ∧ a • ψ.arithmeticAction_1 ![c, 1] = ![c', 1] := by
  obtain ⟨m, α, β, m0, m1, dot_product_singleton_words, rel, exi_136, eventually_distance_bound_of_rationality⟩ := (con_101 o.φ h.1 h'.1).2 le
  have fx : ∀ σ : padic_matrix_set_transform K ≃ₐ[K] padic_matrix_set_transform K, ∀ i < m, σ (α i) - α i = 0 ∧ σ (β i) - β i = 0 := fun σ => by
    obtain ⟨τ', t'⟩ := d' σ
    obtain ⟨τ, t⟩ := d σ
    have h1 := congrArg τ' rel
    simp only [Algebra.smul_def, map_add, map_sum, map_mul, map_pow, map_zero, t'.1, h.2 σ τ' t', commute_local_parameter_pow hf o t' t,
      h'.2 σ τ t] at h1 rel
    refine exi_136 _ _ (Eq.trans ?_ (sub_eq_zero.2 (h1.trans rel.symm)))
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_sub, map_sub]; ring
  choose! a ha using fun i (hi : i ∈ Finset.range m) => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (α i)).2
    fun σ => sub_eq_zero.1 (fx σ i (Finset.mem_range.1 hi)).1
  choose! b hb using fun i (hi : i ∈ Finset.range m) => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (β i)).2
    fun σ => sub_eq_zero.1 (fx σ i (Finset.mem_range.1 hi)).2
  obtain ⟨G, hG⟩ : ∃ G : (ℕ → K) → EmbeddingParameters K 1, ∀ a, G a = ∑ i ∈ Finset.range m, C (a i) * (X 0 ^ i * X 1 ^ (m - i)) :=
    ⟨_, fun _ => rfl⟩
  have g1 : ∀ a, (G a).IsHomogeneous m := fun a => by
    rw [hG]
    refine IsHomogeneous.sum _ _ _ fun i hi => IsHomogeneous.C_mul ?_ _
    simpa only [Nat.add_sub_cancel' (Finset.mem_range.1 hi).le] using
      (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow 1 (m - i))
  have g2 : ∀ {a : ℕ → K} {α : ℕ → padic_matrix_set_transform K}, (∀ i ∈ Finset.range m, algebraMap K _ (a i) = α i) → ∀ c : padic_matrix_set_transform K,
      aeval ![c, 1] (G a) = ∑ i ∈ Finset.range m, α i * c ^ i := fun e c => by
    rw [hG, map_sum]
    exact Finset.sum_congr rfl fun i hi => by simp [e i hi]
  have lift_compatibility_of_intertwining : (-(X 0 ^ m + G b)).IsHomogeneous m := ((isHomogeneous_X_pow 0 m).add (g1 b)).neg
  have level_subgroup_of_matrix_and_polynomial : ∀ c : padic_matrix_set_transform K, aeval ![c, 1] (-(X 0 ^ m + G b)) = -(c ^ m + ∑ i ∈ Finset.range m, β i * c ^ i) := fun c => by
    rw [map_neg, map_add, g2 hb]; simp
  refine ⟨m, ⟨![-(X 0 ^ m + G b), G a], Fin.forall_fin_two.2 ⟨lift_compatibility_of_intertwining, g1 a⟩, fun y hy => ?_⟩, m0, m1, dot_product_singleton_words, ?_,
    fun w c c' e e' => ?_⟩
  · have frame_residual : aeval y (-(X 0 ^ m + G b)) = 0 := hy 0
    have mixed_anticommutator_eq_scaled_delta : aeval y (G a) = 0 := hy 1
    have y2 : y 1 = 0 := by_contra fun n => by
      have e : (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] := funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩)
      refine eventually_distance_bound_of_rationality ((y 1)⁻¹ * y 0) (neg_eq_zero.1 ?_) ?_
      · rw [← level_subgroup_of_matrix_and_polynomial, ← e, aeval_smul_of_homogeneous_3 lift_compatibility_of_intertwining, frame_residual, mul_zero]
      · rw [← g2 ha, ← e, aeval_smul_of_homogeneous_3 (g1 a), mixed_anticommutator_eq_scaled_delta, mul_zero]
    rw [hG, map_neg, map_add, map_sum, Finset.sum_eq_zero fun i hi => by
      simp [y2, Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)]] at frame_residual
    exact funext (Fin.forall_fin_two.2 ⟨by simpa [m0.ne'] using frame_residual, y2⟩)
  · have polynomial_bound_of_joint_filtration : ∀ {a : ℕ → K} {α : ℕ → padic_matrix_set_transform K}, (∀ i ∈ Finset.range m, algebraMap K _ (a i) = α i) →
        aeval ![x, 1] (map (algebraMap K (padic_matrix_set_transform K)) (G a)) = ∑ i ∈ Finset.range m, algebraMap _ _ (α i) * x ^ i := fun e => by
      rw [hG, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i hi => by simp [e i hi]
    change aeval _ (map _ (-(X 0 ^ m + G b))) = aeval _ (map _ (G a)) * _
    rw [map_neg, map_neg, map_add, map_add, polynomial_bound_of_joint_filtration ha, polynomial_bound_of_joint_filtration hb, neg_eq_iff_add_eq_zero, Finset.sum_mul, add_assoc,
      ← Finset.sum_add_distrib]
    exact Eq.trans (congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; ring)) rel
  have com_109 : ∀ A : EmbeddingParameters K 1, algebraMap K (padic_matrix_set_transform K) (eval ![c, 1] A) = aeval ![algebraMap K (padic_matrix_set_transform K) c, 1] A := fun A =>
    (alg_hom_aeval (Algebra.ofId K (padic_matrix_set_transform K)) _ A).trans
      (congrArg (aeval · A) (funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)))
  have shifted_commutator_sandwich_eq_zero := (domain_vector_specialization o.φ w _).2 e'
  rw [map_sub, o.φ.commutes] at shifted_commutator_sandwich_eq_zero
  have mul_106 := Place_1.aeval_sub_eval_valuation_bound (v := w) (y := ![x, o.φ z]) (x := ![algebraMap K _ c, algebraMap K _ c'])
    (Fin.forall_fin_two.2 ⟨e, shifted_commutator_sandwich_eq_zero⟩) (X 0 ^ m + ∑ i ∈ Finset.range m, (C (α i) * X 1 + C (β i)) * X 0 ^ i)
  rw [show aeval ![x, o.φ z] (X 0 ^ m + ∑ i ∈ Finset.range m, (C (α i) * X 1 + C (β i)) * X 0 ^ i) = 0 by
    simpa [Algebra.smul_def] using rel, zero_sub, ← map_neg, w.constant_domain_iff_zero, neg_eq_zero] at mul_106
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : eval ![c, 1] (-(X 0 ^ m + G b)) = eval ![c, 1] (G a) * c' := (algebraMap K (padic_matrix_set_transform K)).injective (by
    rw [map_mul, com_109, com_109, level_subgroup_of_matrix_and_polynomial, g2 ha, neg_eq_iff_add_eq_zero, ← mul_106, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib,
      map_add, map_sum]
    exact congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => by simp; ring))
  have scaled_product_le_scaled_sq : eval ![c, 1] (G a) ≠ 0 := fun n => eventually_distance_bound_of_rationality (algebraMap K _ c)
    (neg_eq_zero.1 (by rw [← level_subgroup_of_matrix_and_polynomial, ← com_109, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, n, zero_mul, map_zero])) (by rw [← g2 ha, ← com_109, n, map_zero])
  exact ⟨_, inv_ne_zero scaled_product_le_scaled_sq, funext (Fin.forall_fin_two.2
    ⟨(congrArg (_ * ·) ad_mul_vec_eq_inclusion_mul_ad_mul_projection).trans (inv_mul_cancel_left₀ scaled_product_le_scaled_sq c'), inv_mul_cancel₀ scaled_product_le_scaled_sq⟩)⟩

end
end AlgebraicCoordinates_1.C
