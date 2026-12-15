module

public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

noncomputable section
open w_arith.AbelianHeights_1.Dual Polynomial NumberField
namespace w_arith.AbelianHeights_1.RelativeForm_1

namespace IntegralGenerators_2

theorem is_integral_eval_of_coeff {p : base_field[X]} (hp : ∀ k, IsIntegral ℤ (p.coeff k)) {x : base_field} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (p.eval x) := by
  rw [eval_eq_sum_range]
  exact Subalgebra.sum_mem (integralClosure ℤ base_field) fun k _ =>
    Subalgebra.mul_mem _ (hp k) (Subalgebra.pow_mem _ hx k)

theorem nested_eval_mem_and_integral {G : ℕ} {L : Ground_1} {P : MvPolynomial (Fin G) base_field} (h : ground_polynomial_condition L P) (u₀ : Fin G → ℤ) :
    eval_nested_mv_polynomial u₀ P ∈ L ∧ IsIntegral ℤ (eval_nested_mv_polynomial u₀ P) := by
  rw [eval_nested_mv_polynomial, MvPolynomial.eval_eq]
  refine ⟨L.sum_mem fun d _ => L.mul_mem (h d).1 (L.prod_mem fun i _ => pow_mem (intCast_mem L (u₀ i)) (d i)),
    Subalgebra.sum_mem (integralClosure ℤ base_field) fun d _ => Subalgebra.mul_mem _ (h d).2
      (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (Subalgebra.intCast_mem _ _) _)⟩

theorem mem_lifts_of_integral_coeff {f : base_field[X]} (hf : ∀ k, IsIntegral ℤ (f.coeff k)) :
    f ∈ lifts (algebraMap (integralClosure ℤ base_field) base_field) :=
  (lifts_iff_coeff_lifts f).2 fun k => ⟨⟨_, hf k⟩, rfl⟩

theorem is_integral_of_monic_relation {f : base_field[X]} (hm : f.Monic) (hf : ∀ k, IsIntegral ℤ (f.coeff k)) {α : base_field}
    (hα : f.IsRoot α) : IsIntegral ℤ α := by
  obtain ⟨F, hF, -, h_monic_9⟩ := lifts_and_natDegree_eq_and_monic (mem_lifts_of_integral_coeff hf) hm
  have : IsIntegral (integralClosure ℤ base_field) α := ⟨F, h_monic_9, by rw [← eval_map, hF]; exact hα⟩
  exact isIntegral_trans α this

theorem integral_coeff_div_linear {f : base_field[X]} (hf : ∀ k, IsIntegral ℤ (f.coeff k)) {α : base_field}
    (hα : IsIntegral ℤ α) (k : ℕ) : IsIntegral ℤ ((f /ₘ (X - C α)).coeff k) := by
  obtain ⟨F, hF⟩ := mem_lifts_of_integral_coeff hf
  rw [coe_mapRingHom] at hF
  have : f /ₘ (X - C α) = (F /ₘ (X - C ⟨α, hα⟩)).map (algebraMap (integralClosure ℤ base_field) base_field) := by
    rw [map_divByMonic _ (monic_X_sub_C _), hF]
    simp
  rw [this, coeff_map]
  exact ((F /ₘ (X - C ⟨α, hα⟩)).coeff k).2

open scoped Classical in
theorem root_embedding_sum {E : Type} [Field E] (φ ψ : base_field →+* E) {f : base_field[X]} {α s : base_field} (hα : f.IsRoot α)
    (hs : f.derivative.eval α * s = 1) (hφψ : ∀ k, φ (f.coeff k) = ψ (f.coeff k)) :
    ∑ k : Fin f.natDegree, φ (α ^ (k : ℕ)) * ψ ((f /ₘ (X - C α)).coeff k * s) =
      if φ α = ψ α then 1 else 0 := by
  set q := f /ₘ (X - C α) with hq
  have hf : (X - C α) * q = f := mul_divByMonic_eq_iff_isRoot.2 hα
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by rintro rfl; simp at hs
  have exists_weighted_homogeneous_monic_relation : q.natDegree < f.natDegree := by
    have := natDegree_pos_iff_degree_pos.2 (degree_pos_of_root eq_zero_of_rat_mul_integral hα)
    rw [hq, natDegree_divByMonic f (monic_X_sub_C α), natDegree_X_sub_C]
    omega
  have hsum : ∑ k : Fin f.natDegree, φ (α ^ (k : ℕ)) * ψ (q.coeff k * s) = (q.map ψ).eval (φ α) * ψ s := by
    rw [eval_eq_sum_range' (natDegree_map_le.trans_lt exists_weighted_homogeneous_monic_relation), Finset.sum_mul,
      ← Fin.sum_univ_eq_sum_range (fun k => (q.map ψ).coeff k * φ α ^ k * ψ s)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_map, map_pow, map_mul]
    ring
  rw [hsum]
  split_ifs with h
  · have h_loc_18864 : q.eval α = f.derivative.eval α := by
      rw [← hf, derivative_mul]
      simp
    rw [h, eval_map, eval₂_at_apply, h_loc_18864, ← map_mul, hs, map_one]
  · have is_unit_of_matrix_base_change : f.map ψ = f.map φ := by
      ext k
      rw [coeff_map, coeff_map, hφψ]
    have hz : (f.map ψ).eval (φ α) = 0 := by
      rw [is_unit_of_matrix_base_change, eval_map, eval₂_at_apply, hα.eq_zero, map_zero]
    rw [← hf, Polynomial.map_mul, eval_mul] at hz
    simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hz
    rw [(mul_eq_zero.1 hz).resolve_left (sub_ne_zero.2 h), zero_mul]

theorem sum_map_products_factor {E : Type} [CommRing E] (φ ψ : base_field →+* E) {J R : Type} [Fintype J] [Fintype R] [DecidableEq R]
    {κ : R → Type} [∀ x, Fintype (κ x)] (θ θ' : J → base_field) (A B : ∀ x, κ x → base_field) :
    ∑ p : J × (∀ x, κ x), φ (θ p.1 * ∏ x, A x (p.2 x)) * ψ (θ' p.1 * ∏ x, B x (p.2 x)) =
      (∑ j, φ (θ j) * ψ (θ' j)) * ∏ x, ∑ k, φ (A x k) * ψ (B x k) := by
  rw [Fintype.prod_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [map_mul, map_prod, Finset.prod_mul_distrib]
  ring

variable [Algebra base_field ℂ]

def conjugate_intermediate_field (σ : ℂ ≃+* ℂ) : IntermediateField ℚ base_field :=
  (RingHom.eqLocusField ((σ : ℂ →+* ℂ).comp (algebraMap base_field ℂ)) (algebraMap base_field ℂ)).toIntermediateField
    fun q => by simp [RingHom.eqLocusField]

theorem mem_conjugate_intermediate_field_iff_fixed {σ : ℂ ≃+* ℂ} {y : base_field} : y ∈ conjugate_intermediate_field σ ↔ σ (algebraMap base_field ℂ y) = algebraMap base_field ℂ y :=
  Iff.rfl

theorem integral_separability_witness_of_dvd {L : Ground_1} {m m' : ℕ} {J : Type} [Fintype J] {θ θ' : J → base_field}
    (h : IntegralSeparabilityWitness L m θ θ') (hm : m ∣ m') : IntegralSeparabilityWitness L m' θ θ' := by
  obtain ⟨c, rfl⟩ := hm
  refine ⟨fun j => ⟨(h.exists_int_of_linear_tests j).1, (h.exists_int_of_linear_tests j).2.1, ?_⟩, h.one, h.zero⟩
  have := ((h.exists_int_of_linear_tests j).2.2).mul (isIntegral_algebraMap (R := ℤ) (A := base_field) (x := (c : ℤ)))
  convert this using 1
  push_cast
  ring

theorem separability_of_monic_family {L L' : Ground_1} {m n : ℕ} {J : Type} [Fintype J] {θ θ' : J → base_field} (hd : IntegralSeparabilityWitness L m θ θ')
    {R : Type} [Fintype R] [DecidableEq R] (f : R → base_field[X]) (α s : R → base_field) (hm : ∀ x, (f x).Monic)
    (hf : ∀ x k, (f x).coeff k ∈ L ∧ IsIntegral ℤ ((f x).coeff k)) (hα : ∀ x, (f x).IsRoot (α x))
    (hs : ∀ x, (f x).derivative.eval (α x) * s x = 1) (hns : ∀ x, IsIntegral ℤ (n * s x)) (h_mem_1872 : L ≤ L')
    (h_arg_2753 : ∀ x, α x ∈ L')
    (hfix : ∀ σ, preserves_edge_data σ L → (∀ x, σ (algebraMap base_field ℂ (α x)) = algebraMap base_field ℂ (α x)) → preserves_edge_data σ L') :
    ∃ (J' : Type) (_ : Fintype J') (ϑ h_loc_19482 : J' → base_field), IntegralSeparabilityWitness L' (m * n ^ Fintype.card R) ϑ h_loc_19482 := by
  have h_loc_9477 : ∀ x, IsIntegral ℤ (α x) := fun x => is_integral_of_monic_relation (hm x) (fun k => (hf x k).2) (hα x)
  set A : ∀ x, Fin (f x).natDegree → base_field := fun x k => α x ^ (k : ℕ)
  set B : ∀ x, Fin (f x).natDegree → base_field := fun x k => (f x /ₘ (X - C (α x))).coeff k * s x
  refine ⟨J × ((x : R) → Fin (f x).natDegree), inferInstance, fun p => θ p.1 * ∏ x, A x (p.2 x),
    fun p => θ' p.1 * ∏ x, B x (p.2 x), ⟨fun p => ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact L'.mul_mem (h_mem_1872 (hd.exists_int_of_linear_tests p.1).1) (prod_mem fun x _ => pow_mem (h_arg_2753 x) _)
  · exact (hd.exists_int_of_linear_tests p.1).2.1.mul (IsIntegral.prod _ fun x _ => (h_loc_9477 x).pow _)
  · have key : ((m * n ^ Fintype.card R : ℕ) : base_field) * (θ' p.1 * ∏ x, B x (p.2 x)) =
        (m * θ' p.1) * ∏ x, (f x /ₘ (X - C (α x))).coeff (p.2 x) * (n * s x) := by
      simp only [B, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      push_cast
      ring
    rw [key]
    exact (hd.exists_int_of_linear_tests p.1).2.2.mul (IsIntegral.prod _ fun x _ =>
      (integral_coeff_div_linear (fun k => (hf x k).2) (h_loc_9477 x) _).mul (hns x))
  · have := sum_map_products_factor (RingHom.id base_field) (RingHom.id base_field) θ θ' A B
    simp only [RingHom.id_apply] at this
    rw [this, hd.one, one_mul]
    refine Finset.prod_eq_one fun x _ => ?_
    simpa using root_embedding_sum (RingHom.id base_field) (RingHom.id base_field) (hα x) (hs x) fun k => rfl
  · intro σ hσ
    have := sum_map_products_factor ((σ : ℂ →+* ℂ).comp (algebraMap base_field ℂ)) (algebraMap base_field ℂ) θ θ' A B
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at this
    rw [this]
    by_cases hL : preserves_edge_data σ L
    · obtain ⟨x, hx⟩ : ∃ x, σ (algebraMap base_field ℂ (α x)) ≠ algebraMap base_field ℂ (α x) := by
        by_contra! h
        exact hσ (hfix σ hL h)
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ x) ?_)
      simpa [A, B, hx] using root_embedding_sum ((σ : ℂ →+* ℂ).comp (algebraMap base_field ℂ)) (algebraMap base_field ℂ) (hα x) (hs x)
        fun k => hL ⟨_, (hf x k).1⟩
    · rw [hd.zero σ hL, zero_mul]

end IntegralGenerators_2

open IntegralGenerators_2

theorem number_field_polynomial_of_finite_bound : matrix_approximation_dedekind_hypothesis → number_ring_condition_4 := by
  intro hbase _ L _ ι _ G δ n u₀ l Φ hn hΦ
  classical
  obtain ⟨J, _, θ, θ', hd⟩ := hbase L
  choose a b r hab heq height_ratio_le using fun i => (hΦ i).simple
  choose c hc uniform_point_valuation_bound using height_ratio_le
  set f : ι → base_field[X] := fun i => (Φ i).map (eval_nested_mv_polynomial u₀) with h_arg_5757
  have hn' : (n : base_field) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hm : ∀ i, (f i).Monic := fun i => (hΦ i).monic.map _
  have hf : ∀ i k, (f i).coeff k ∈ L ∧ IsIntegral ℤ ((f i).coeff k) := fun i k => by
    rw [h_arg_5757, coeff_map]
    exact nested_eval_mem_and_integral ((hΦ i).exists_int_of_linear_tests.2 k) u₀
  have h_loc_18740 : ∀ i k, IsIntegral ℤ (((b i).map (eval_nested_mv_polynomial u₀)).coeff k) := fun i k => by
    rw [coeff_map]
    exact (nested_eval_mem_and_integral (hab i k).2 u₀).2
  have hbf : ∀ i α, (f i).IsRoot α →
      ((b i).map (eval_nested_mv_polynomial u₀)).eval α * (f i).derivative.eval α = eval_nested_mv_polynomial u₀ (r i) := by
    intro i α hα
    have h := congrArg (fun P => (P.map (eval_nested_mv_polynomial u₀)).eval α) (heq i)
    have h0 : ((Φ i).map (eval_nested_mv_polynomial u₀)).eval α = 0 := hα
    simp only [Polynomial.map_add, Polynomial.map_mul, ← derivative_map, map_C, eval_add, eval_mul, eval_C, h0,
      mul_zero, zero_add] at h
    exact h
  have scaled_root_bound : ∀ i α, α ∈ (f i).roots.toFinset ↔ (f i).IsRoot α := fun i α => by
    rw [Multiset.mem_toFinset, mem_roots (hm i).ne_zero]
  set S : Finset base_field := Finset.univ.biUnion fun i => (f i).roots.toFinset
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set base_field)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  set L' : Ground_1 := L ⊔ IntermediateField.adjoin ℚ (S : Set base_field)
  have : NumberField L' := { }
  have h_mem_1457 : ∀ i α, (f i).IsRoot α → α ∈ L' := fun i α h => (le_sup_right : _ ≤ L')
    (IntermediateField.subset_adjoin ℚ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (scaled_root_bound i α).2 h⟩))
  let R := Σ i : ι, {α // α ∈ (f i).roots.toFinset}
  have hcard : Fintype.card R ≤ Fintype.card ι * δ := by
    rw [Fintype.card_sigma]
    calc ∑ i, Fintype.card {α // α ∈ (f i).roots.toFinset} ≤ ∑ _i : ι, δ := Finset.sum_le_sum fun i _ => by
          rw [Fintype.card_coe]
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (hΦ i).degree))
      _ = Fintype.card ι * δ := by simp
  have hs : ∀ x : R, (f x.1).derivative.eval (x.2 : base_field) *
      (((b x.1).map (eval_nested_mv_polynomial u₀)).eval (x.2 : base_field) * c x.1 / n) = 1 := by
    rintro ⟨i, α, hα⟩
    have h1 := hbf i α ((scaled_root_bound i α).1 hα)
    calc (f i).derivative.eval α * (((b i).map (eval_nested_mv_polynomial u₀)).eval α * c i / n)
        = ((b i).map (eval_nested_mv_polynomial u₀)).eval α * (f i).derivative.eval α * c i / n := by ring
      _ = 1 := by rw [h1, uniform_point_valuation_bound i, div_self hn']
  have hns : ∀ x : R, IsIntegral ℤ ((n : base_field) * (((b x.1).map (eval_nested_mv_polynomial u₀)).eval (x.2 : base_field) * c x.1 / n)) := by
    rintro ⟨i, α, hα⟩
    have h2 : (n : base_field) * (((b i).map (eval_nested_mv_polynomial u₀)).eval α * c i / n) = ((b i).map (eval_nested_mv_polynomial u₀)).eval α * c i := by
      field_simp
    rw [h2]
    exact (is_integral_eval_of_coeff (h_loc_18740 i) (is_integral_of_monic_relation (hm i) (fun k => (hf i k).2) ((scaled_root_bound i α).1 hα))).mul (hc i)
  have hfix : ∀ σ, preserves_edge_data σ L → (∀ x : R, σ (algebraMap base_field ℂ x.2) = algebraMap base_field ℂ x.2) → preserves_edge_data σ L' := by
    intro σ hL hR
    have hle : L' ≤ conjugate_intermediate_field σ := sup_le (fun y hy => hL ⟨y, hy⟩) (IntermediateField.adjoin_le_iff.2 fun y hy => by
      obtain ⟨i, -, hy⟩ := Finset.mem_biUnion.1 hy
      exact mem_conjugate_intermediate_field_iff_fixed.2 (hR ⟨i, y, hy⟩))
    exact fun y => hle y.2
  obtain ⟨J', _, ϑ, h_loc_19482, hd'⟩ := separability_of_monic_family (L' := L') (n := n) hd (R := R) (fun x => f x.1) (fun x => (x.2 : base_field))
    (fun x => ((b x.1).map (eval_nested_mv_polynomial u₀)).eval (x.2 : base_field) * c x.1 / n) (fun x => hm x.1) (fun x => hf x.1)
    (fun x => (scaled_root_bound _ _).1 x.2.2) hs hns le_sup_left (fun x => h_mem_1457 _ _ ((scaled_root_bound _ _).1 x.2.2)) hfix
  exact ⟨L', inferInstance, J', inferInstance, ϑ, h_loc_19482, le_sup_left, h_mem_1457,
    integral_separability_witness_of_dvd hd' (mul_dvd_mul_left _ (pow_dvd_pow _ hcard))⟩

end w_arith.AbelianHeights_1.RelativeForm_1
