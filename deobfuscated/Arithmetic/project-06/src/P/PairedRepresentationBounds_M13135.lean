module
public import P.ArithmeticAction_M30148

@[expose] public section

open Corollaries_1 UpperHalfPlane Matrix Real Filter Topology Polynomial
open scoped MatrixGroups Classical

namespace PrimeValuations.A
noncomputable section
variable {O : ValuationSubring ℂ} {N : ℕ} [Fact (1 < N)]

theorem theta_conjugation_inverse_matrix : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans Fact.out).ne'
theorem prime_complex_subring_mem {z : ℂ} (h : z ∈ IterateUpperBound.prime_complex_subring N) : z ∈ O := by
  refine (Subring.closure_le (t := O.toSubring)).2 ?_ h
  rintro _ rfl
  refine mem_of_pow_mem_2 (n := N) (zero_lt_one.trans Fact.out).ne' ?_
  rw [← AddChar.map_nsmul_eq_pow]
  simp
theorem inverses_mem_of_product_inverse (h : (6 * N : ℂ)⁻¹ ∈ O) : (2 : ℂ)⁻¹ ∈ O ∧ (3 : ℂ)⁻¹ ∈ O ∧ (N : ℂ)⁻¹ ∈ O := by
  have := theta_conjugation_inverse_matrix (N := N)
  refine ⟨?_, ?_, ?_⟩
  · convert mul_mem (natCast_mem O (3 * N)) h using 1; push_cast; field_simp; norm_num
  · convert mul_mem (natCast_mem O (2 * N)) h using 1; push_cast; field_simp; norm_num
  · convert mul_mem (natCast_mem O 6) h using 1; push_cast; field_simp
theorem torsion_coordinate_hom (h : (6 * N : ℂ)⁻¹ ∈ O) {a : Fin 2 → ZMod N} (ha : a ≠ 0) : Hom O N 1 (·.x N a) := by
  have := theta_conjugation_inverse_matrix (N := N)
  have : (π : ℂ) ≠ 0 := by simp
  refine ⟨_, mem_graded_action_of_coefficients ((IterateUpperBound.modular_torsion_value_expansion N a ha).expansion_const_mul ((2 * π) ^ 2)⁻¹) fun n => ?_, funext fun P => ?_⟩
  · convert neg_mem (mul_mem (mul_mem (inverses_mem_of_product_inverse h).1 h) (prime_complex_subring_mem (IterateUpperBound.scaled_residue_pair_coeff_mem N a ha n))) using 1
    simp only [PowerSeries.coeff_C_mul]; field_simp; ring
  · simp only [DifferentialGeneratingSystem.x, Pi.mul_apply, pow_one, coordinate_weight]; field_simp

theorem theta_bound_of_reduced_periods {β : Type} (Φ : SL(2, ℤ) → β) (h : ∀ g g', modular_vector_action (N := N) g = modular_vector_action g' → Φ g = Φ g')
    (T : SL(2, ℤ) → β → β) (e : ∀ g k, T k (Φ g) = Φ (g * k)) :
    ∃ s : Finset β, (∀ x, x ∈ s ↔ ∃ g, Φ g = x) ∧ ∀ k, Set.BijOn (T k) s s := by
  have f : (Set.range Φ).Finite := (Set.finite_range (Φ ∘ Function.invFun (modular_vector_action (N := N)))).subset (by
    rintro _ ⟨g, rfl⟩; exact ⟨modular_vector_action g, h _ _ (Function.invFun_eq ⟨g, rfl⟩)⟩)
  refine ⟨f.toFinset, fun x => f.mem_toFinset, fun k => ?_⟩
  rw [f.coe_toFinset]
  refine (f.surjOn_iff_bijOn_of_mapsTo (by rintro _ ⟨g, rfl⟩; exact ⟨_, (e g k).symm⟩)).1 ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨_, ⟨g * k⁻¹, rfl⟩, by rw [e, inv_mul_cancel_right]⟩
theorem coeff_prod_linear_apply {ι : Type} (s : Finset ι) (F : ι → DifferentialGeneratingSystem → ℂ) (P : DifferentialGeneratingSystem) (n : ℕ) :
    (∏ i ∈ s, (X + C (F i))).coeff n P = (∏ i ∈ s, (X + C (F i P))).coeff n := by
  have := coeff_map (p := ∏ i ∈ s, (X + C (F i))) (Pi.evalRingHom (fun _ => ℂ) P) n
  simpa [Polynomial.map_prod] using this.symm
theorem modular_vector_compatibility (Φ : SL(2, ℤ) → DifferentialGeneratingSystem → ℂ) (h : ∀ g g', modular_vector_action (N := N) g = modular_vector_action g' → Φ g = Φ g')
    (e : ∀ g k P, Φ g (arithmeticAction_1 k P) = Φ (g * k) P) (m : ∀ g, Φ g ∈ GradedPowerSeriesAction O N) {P : DifferentialGeneratingSystem} (c : P.c₄ ∈ O) : Φ 1 P ∈ O := by
  obtain ⟨s, s1, s2⟩ := theta_bound_of_reduced_periods Φ h (fun k F => F ∘ arithmeticAction_1 k) fun g k => funext (e g k)
  refine neg_mem_iff.1 (root_monic_mem (q := ∏ F ∈ s, (X + C (F P))) (monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _)
    (fun n => ?_) (by rw [eval_prod]; exact Finset.prod_eq_zero ((s1 _).2 ⟨1, rfl⟩) (by simp)))
  obtain ⟨H, hH⟩ := invariant_eq_polynomial_discriminant (Hom.exists_etale_chart_auxiliary (O := O) (N := N) (k := 0) (by
    simpa using Hom.coeff (k := 0) (s := s) (F := fun F => F) (fun F hF => ⟨F, by
      obtain ⟨g, rfl⟩ := (s1 F).1 hF; exact m g, by simp⟩) n)) fun k P => by
    rw [coeff_prod_linear_apply, coeff_prod_linear_apply]
    exact congrArg (coeff · n) (Finset.prod_nbij _ (s2 k).1 (s2 k).2.1 (s2 k).2.2 fun _ _ => rfl)
  rw [← coeff_prod_linear_apply s fun F => F, hH, combine_residue_coordinates_with_add_hom, show P.c₄ ^ 3 = algebraMap O ℂ (⟨_, c⟩ ^ 3) from rfl, aeval_algebraMap_apply]
  exact Subtype.prop _
theorem torsion_x_mem_valuation_subring (h : (6 * N : ℂ)⁻¹ ∈ O) {P : DifferentialGeneratingSystem} (c : P.c₄ ∈ O) {a : Fin 2 → ZMod N} (ha : a ≠ 0) : P.x N a ∈ O := by
  have := modular_vector_compatibility (N := N) (fun g P => P.x N (modular_vector_action g a) ^ 6) (fun g g' e => by rw [e])
    (fun g k P => by rw [arithmetic_action_torsion_coordinate, modular_vector_action_mul]) (fun g => Hom.exists_etale_chart_auxiliary (k := 1) ((torsion_coordinate_hom h (modular_vector_action_ne_zero g ha)).pow 6)) c
  rw [modular_vector_action_one] at this
  exact mem_of_pow_mem_2 (by norm_num) this
theorem coordinate_difference_not_nonunit (h : (6 * N : ℂ)⁻¹ ∈ O) {P : DifferentialGeneratingSystem} (c : P.c₄ ∈ O) {a b : Fin 2 → ZMod N} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a ≠ b) (h2 : a ≠ -b) : P.x N a - P.x N b ∉ O.nonunits := by
  have W := IterateUpperBound.modular_function_of_valuation valuation_condition_holds combined_arithmetic_conditions.1 N
  have := modular_vector_compatibility (N := N) (fun g P => (P.x N (modular_vector_action g a) - P.x N (modular_vector_action g b))⁻¹ ^ 12) (fun g g' e => by rw [e])
    (fun g k P => by rw [arithmetic_action_torsion_coordinate, arithmetic_action_torsion_coordinate, modular_vector_action_mul, modular_vector_action_mul]) (fun g => by
      obtain ⟨-, m, A, β, β', evr_100, -, blm_100⟩ := W _ _ (modular_vector_action_ne_zero g ha) (modular_vector_action_ne_zero g hb) ((modular_vector_action_injective g).ne h1)
        fun e => h2 (modular_vector_action_injective g (e.trans (mulVec_neg _ _).symm))
      convert mul_mem (constant_mem_graded_action (pow_mem (inverses_mem_of_product_inverse h).2.2 m)) (fourier_series_mem_graded_action blm_100 fun n => prime_complex_subring_mem (evr_100 n).2) using 1
      funext P
      have := theta_conjugation_inverse_matrix (N := N)
      simp only [Pi.mul_apply, residue_pair_modular_value, DifferentialGeneratingSystem.x, ← P.scaled_ball_mean_le_integral, ← sub_div, inv_div, div_pow, inv_pow, div_div_eq_mul_div]
      rw [← mul_div_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ this), ← pow_mul]) c
  simp only [modular_vector_action_one] at this
  rw [O.mem_nonunits_iff_or, not_or, not_not]
  exact ⟨by rw [DifferentialGeneratingSystem.x, DifferentialGeneratingSystem.x, ← sub_div]; exact div_ne_zero (sub_ne_zero.2 ((W a b ha hb h1 h2).1 _)) (generator_u_ne_zero P),
    mem_of_pow_mem_2 (by norm_num) this⟩

theorem coefficient_property_of_finite_expansion : FilteredValuationUnit := fun O N P hN h c a ha => by
  have : Fact (1 < N) := ⟨hN⟩
  exact ⟨torsion_x_mem_valuation_subring h c ha, fun b hb k => not_not.1 fun n => coordinate_difference_not_nonunit h c ha hb (not_or.1 n).1 (not_or.1 n).2 k⟩

def PairedRepresentationBounds (P : DifferentialGeneratingSystem) : Prop := P.c₄ ≠ 0 ∧ P.c₆ ≠ 0
variable (O) in
def BoundedProductRing (θ : DifferentialGeneratingSystem → ℂ) : Subring (DifferentialGeneratingSystem → ℂ) := Subring.closure {F | (∃ c ∈ O, F = fun _ => c) ∨ F = DifferentialGeneratingSystem.c₄ ∨ F = DifferentialGeneratingSystem.c₆ ∨ F = θ}
variable {θ : DifferentialGeneratingSystem → ℂ}
theorem const_mem_bounded_product_ring {c : ℂ} (h : c ∈ O) : (fun _ => c) ∈ BoundedProductRing O θ := Subring.subset_closure (.inl ⟨c, h, rfl⟩)
theorem c_four_mem_bounded_product_ring : DifferentialGeneratingSystem.c₄ ∈ BoundedProductRing O θ := Subring.subset_closure (.inr (.inl rfl))
theorem c_six_mem_bounded_product_ring : DifferentialGeneratingSystem.c₆ ∈ BoundedProductRing O θ := Subring.subset_closure (.inr (.inr (.inl rfl)))
theorem parameter_mem_bounded_product_ring : θ ∈ BoundedProductRing O θ := Subring.subset_closure (.inr (.inr (.inr rfl)))
theorem bounded_product_ring_le : BoundedProductRing O 0 ≤ BoundedProductRing O θ := Subring.closure_le.2 (by
  rintro _ (⟨c, h, rfl⟩ | rfl | rfl | rfl); exacts [const_mem_bounded_product_ring h, c_four_mem_bounded_product_ring, c_six_mem_bounded_product_ring, zero_mem _])
theorem exists_bounded_product_representative {k : ℕ} {F : DifferentialGeneratingSystem → ℂ} (h : Hom O N k F) (inv : ∀ g P, F (arithmeticAction_1 g P) = F P) :
    ∃ R ∈ BoundedProductRing O 0, ∀ P, PairedRepresentationBounds P → F P = R P := by
  obtain ⟨a, a', b, b', n, e1, e2, e⟩ : ∃ a a' b b' n, a + a' = 2 ∧ b + b' = 1 ∧ k + 2 * (a + 1) + 3 * (b + 1) = 6 * n :=
    ⟨(k + 2) % 3, 2 - (k + 2) % 3, (k + 1) % 2, 1 - (k + 1) % 2,
      (k + 2 * ((k + 2) % 3 + 1) + 3 * ((k + 1) % 2 + 1)) / 6, by omega, by omega, by omega⟩
  obtain ⟨H, hH⟩ := invariant_eq_polynomial_discriminant (Hom.exists_etale_chart_auxiliary (e ▸ (h.mul (hom_c_four.pow (a + 1))).mul (hom_c_six.pow (b + 1))))
    fun g P => by simp only [Pi.mul_apply, Pi.pow_apply, inv, arithmetic_action_preserves_c_four, arithmetic_action_preserves_c_six]
  simp only [Pi.mul_apply, Pi.pow_apply] at hH
  have definable_coordinate_bounds : ∀ (H : O[X]) (r : O), aeval (r : ℂ) H = 0 → X - C r ∣ H := fun H r e => dvd_iff_isRoot.2
    (Subtype.ext ((aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) r H).symm.trans e))
  have pt : ∀ z, ∃ P : DifferentialGeneratingSystem, modular_discriminant P.τ = z := fun z =>
    let ⟨τ, h⟩ := combined_arithmetic_conditions.1.1 z; let ⟨P, e⟩ := exists_differential_system τ; ⟨P, e ▸ h⟩
  obtain ⟨H, rfl⟩ := definable_coordinate_bounds H 0 (by
    obtain ⟨P, e⟩ := pt 0
    have := hH P
    rw [e, pow_eq_zero_iff (n := 3) (by norm_num) |>.1 ((combine_residue_coordinates_with_add_hom P).symm.trans e)] at this
    simpa using this.symm)
  obtain ⟨H, rfl⟩ := definable_coordinate_bounds H 1728 (by
    obtain ⟨P, e⟩ := pt 1728
    have := hH P
    rw [e, pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((discriminant_sub_eq_square P).symm.trans (sub_eq_zero.2 e))] at this
    change aeval (1728 : ℂ) H = 0
    simpa using this.symm)
  refine ⟨DifferentialGeneratingSystem.c₄ ^ a' * DifferentialGeneratingSystem.c₆ ^ b' * ∑ i ∈ Finset.range (H.natDegree + 1), (fun _ => (H.coeff i : ℂ)) * (DifferentialGeneratingSystem.c₄ ^ 3) ^ i,
    mul_mem (mul_mem (pow_mem c_four_mem_bounded_product_ring _) (pow_mem c_six_mem_bounded_product_ring _))
      (sum_mem fun i _ => mul_mem (const_mem_bounded_product_ring (H.coeff i).2) (pow_mem (pow_mem c_four_mem_bounded_product_ring _) _)), fun P g => ?_⟩
  have := hH P
  simp only [map_mul, map_sub, aeval_X, map_zero, sub_zero, map_ofNat] at this
  rw [discriminant_sub_eq_square, combine_residue_coordinates_with_add_hom, aeval_eq_sum_range] at this
  refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (a + 1) g.1) (pow_ne_zero (b + 1) g.2)) ?_
  rw [← mul_assoc, this]
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_apply]
  rw [show P.c₆ ^ 2 = P.c₆ ^ b' * P.c₆ ^ (b + 1) by rw [← pow_add]; congr 1; omega]
  nth_rw 1 [show P.c₄ ^ 3 = P.c₄ ^ a' * P.c₄ ^ (a + 1) by rw [← pow_add]; congr 1; omega]
  simp only [Algebra.smul_def, ValuationSubring.algebraMap_apply]
  ring

theorem arithmetic_action_orbit_bound {β : Type} [DecidableEq β] {s : Finset β} {T : SL(2, ℤ) → β → β} (hT : ∀ k, Set.BijOn (T k) s s) (t : β → DifferentialGeneratingSystem → ℂ)
    (t1 : ∀ x ∈ s, Hom O N 1 (t x)) (t2 : ∀ k x P, t x (arithmeticAction_1 k P) = t (T k x) P) {x₀ : β} (h0 : x₀ ∈ s) :
    (∃ (n : ℕ) (R : ℕ → DifferentialGeneratingSystem → ℂ), (∀ i, R i ∈ BoundedProductRing O 0) ∧ ∀ P, PairedRepresentationBounds P → ∀ z,
      ∏ x ∈ s, (z + t x P) = ∑ i ∈ Finset.range n, R i P * z ^ i) ∧
    ∀ r : β → DifferentialGeneratingSystem → ℂ, (∀ x ∈ s, r x ∈ GradedPowerSeriesAction O N) → (∀ k x P, r x (arithmeticAction_1 k P) = r (T k x) P) →
      ∃ S ∈ BoundedProductRing O (t x₀), ∀ P, PairedRepresentationBounds P → S P = r x₀ P * ∏ x ∈ s.erase x₀, (-t x₀ P + t x P) := by
  have key : ∀ q : (DifferentialGeneratingSystem → ℂ)[X], (∀ i, ∃ R ∈ BoundedProductRing O 0, ∀ P, PairedRepresentationBounds P → q.coeff i P = R P) →
      ∃ (n : ℕ) (R : ℕ → DifferentialGeneratingSystem → ℂ), (∀ i, R i ∈ BoundedProductRing O 0) ∧ ∀ P, PairedRepresentationBounds P → ∀ z,
        (q.map (Pi.evalRingHom (fun _ => ℂ) P)).eval z = ∑ i ∈ Finset.range n, R i P * z ^ i := fun q h => by
    choose R a b using h
    exact ⟨_, R, a, fun P g z => by
      rw [eval_map, eval₂_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => by rw [← b i P g]; rfl⟩
  constructor
  · simpa [Polynomial.map_prod, eval_prod] using key _ fun i => exists_bounded_product_representative (Hom.coeff t1 i) fun k P => by
      rw [coeff_prod_linear_apply, coeff_prod_linear_apply]
      exact congrArg (coeff · i) (Finset.prod_nbij _ (hT k).1 (hT k).2.1 (hT k).2.2 fun _ _ => by rw [t2])
  intro r r1 r2
  obtain ⟨n, R, a, b⟩ := key (∑ x ∈ s, C (r x) * ∏ y ∈ s.erase x, (X + C (t y))) fun i => by
    simp only [finsetSum_coeff, coeff_C_mul]
    refine exists_bounded_product_representative (k := 0 + 1 * (s.card - 1 - i)) (Hom.pol_100 fun x hx => Hom.mul ⟨_, r1 x hx, by simp⟩
      (Finset.card_erase_of_mem hx ▸ Hom.coeff (fun y hy => t1 y (Finset.mem_of_mem_erase hy)) i)) fun k P => ?_
    simp only [Finset.sum_apply, Pi.mul_apply, coeff_prod_linear_apply, r2, t2]
    refine Finset.sum_nbij _ (hT k).1 (hT k).2.1 (hT k).2.2 fun x hx => ?_
    rw [← Finset.prod_image (f := fun y => X + C (t y P)) ((hT k).2.1.mono (Finset.erase_subset x s))]
    congr 4
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_erase, Finset.coe_erase,
      (hT k).2.1.image_sdiff_subset (Set.singleton_subset_iff.2 hx), (hT k).image_eq, Set.image_singleton]
  refine ⟨∑ i ∈ Finset.range n, R i * (-t x₀) ^ i, sum_mem fun i _ => mul_mem (bounded_product_ring_le (a i))
    (pow_mem (neg_mem parameter_mem_bounded_product_ring) _), fun P g => ?_⟩
  have := b P g (-t x₀ P)
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_add, map_X, map_C,
    eval_finsetSum, eval_mul, eval_prod, eval_add, eval_X, eval_C, Pi.evalRingHom_apply] at this
  rw [Finset.sum_eq_single_of_mem x₀ h0 fun x _ ne => mul_eq_zero_of_right _
    (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ne.symm, h0⟩) (neg_add_cancel _))] at this
  simpa using this.symm
end
end PrimeValuations.A
