module
public import P.IsScalarMatrix_M39924
import P.ValuationStableAutomorphism_M24316
import P.MulVecNeZeroOfLeftInverse_M61590
import P.JInvariantNeZero_M30986
import P.PrimeOrderLeDegreeMulOrder_M98902
import P.FinitePlaceValuationNatCastLeOne_M90777
import P.HeightAlgebraMap_M65979

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical
private lemma valuation_le_one_of_order_nonneg_2 {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {x : L} (h : 0 ≤ finite_place_order w x) : w.valuation L x ≤ 1 := by
  have h' : WithZero.log (w.valuation L x) ≤ 0 := by
    unfold finite_place_order at h
    linarith
  simpa using WithZero.le_exp_of_log_le h'

private lemma finite_place_order_pos_of_valuation_lt_one {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {x : L} (hx : x ≠ 0) (h : w.valuation L x < 1) :
    0 < finite_place_order w x := by
  have wed_100 : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (w.valuation L x) < 0 :=
    (WithZero.log_lt_iff_lt_exp wed_100).2 (by simpa using h)
  unfold finite_place_order
  omega

private lemma ring_hom_ext_of_primitive_element {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    {x : F} (hx : IntermediateField.adjoin ℚ {x} = ⊤) {a b : F →+* L} (h : a x = b x) : a = b := by
  let e := (IntermediateField.topEquiv (F := ℚ) (E := F)).toAlgHom
  have key : a.toRatAlgHom.comp e = b.toRatAlgHom.comp e := by
    refine IntermediateField.algHom_ext_of_eq_adjoin ℚ hx.symm ?_
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact h
  ext y
  exact congrArg (fun φ => φ ⟨y, IntermediateField.mem_top⟩) key

private lemma order_bound_of_degree {L : Type} [Field L] [NumberField L] (E : IntermediateField ℚ L)
    {w : HeightOneSpectrum (𝓞 L)} {l d : ℕ} (hl : l.Prime) (hE : finrank ℚ E ≤ d ^ 2) (hd : 0 < d)
    {y : L} (hy : y ∈ E) (hpos : 0 < finite_place_order w y) :
    (finite_place_order w (l : L) : ℝ) / d ^ 2 ≤ finite_place_order w y := by
  have h1 : (finite_place_order w (l : L) : ℝ) ≤ (finrank ℚ E : ℝ) * finite_place_order w y := by
    exact_mod_cast prime_order_le_degree_mul_order E hl hy hpos
  have h2 : (finrank ℚ E : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hE
  have h3 : (0 : ℝ) < finite_place_order w y := by exact_mod_cast hpos
  have has_deriv_at_linear_mul_difference : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ has_deriv_at_linear_mul_difference]
  nlinarith
theorem large_prime_frame_estimate (h_le_4780 : weierstrass_scaling_condition_1) {F : Type} [Field F] [NumberField F]
    {W : WeierstrassCurve F} {p d : ℕ} [Fact p.Prime] {L : Type} [Field L] [NumberField L]
    (f : Frame W p L) (hW : weierstrass_field_generator_condition W p) (hd : finrank ℚ F ≤ d) (hp : 10 ^ 40 ≤ p)
    {a b : F →+* L} (hab : a ≠ b) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (h_measurable_40 : residue_matrix_period_condition ψ (f.τ a) (f.τ b)) (Z : Finset (HeightOneSpectrum (𝓞 L)))
    (r : HeightOneSpectrum (𝓞 L) → ℕ)
    (int_109 : ∀ w ∈ Z, (r w).Prime ∧ w.valuation L (r w : L) < 1 ∧ finite_place_order w (6 * p : L) = 0 ∧
      0 ≤ finite_place_order w (a (jInv_1 W)) ∧ ∃ s : L ≃ₐ[ℚ] L,
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp a = b ∧
          ((f.S s a).adjugate * ψ).trace = 0) :
    (∑ w ∈ Z, (finite_place_order w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
      16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv_1 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨hΔ, commute_adjoin_of_commute_pow, hadj, -⟩ := hW
  have hF : 0 < finrank ℚ F := Module.finrank_pos
  have has_matrix_derivative_at_ratio : 0 < d := hF.trans_le hd
  have h_diff_80 : finrank ℚ F ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hd 2
  have hj0 := j_invariant_ne_zero hΔ commute_adjoin_of_commute_pow
  have h_loc_13943 := j_invariant_ne_exceptional_value hΔ commute_adjoin_of_commute_pow
  have h_ne_zero_991 : a (jInv_1 W) ≠ 0 := (map_ne_zero a).2 hj0
  have h_ne_8 : a (jInv_1 W) ≠ 1728 := by
    intro h
    apply h_loc_13943
    apply a.injective
    rw [h, map_ofNat]
  have h_loc_23280 : b (jInv_1 W) ≠ 0 := (map_ne_zero b).2 hj0
  have h_ne_149 : b (jInv_1 W) ≠ 1728 := by
    intro h
    apply h_loc_13943
    apply b.injective
    rw [h, map_ofNat]
  have hab' : a (jInv_1 W) ≠ b (jInv_1 W) := fun h => hab (ring_hom_ext_of_primitive_element hadj h)
  have hG := h_le_4780 L f.ι p ![f.τ a, f.τ b] ![a (jInv_1 W), b (jInv_1 W)] ![f.ξ a, f.ξ b] ψ Z
    (fun w => (finite_place_order w (r w : L) : ℝ) / d ^ 2) hp ?_ hab' hψ h_measurable_40 ?_
  rotate_left
  · intro i
    fin_cases i
    · exact ⟨f.invariant a, h_ne_zero_991, h_ne_8, f.map_torsion_coordinate_2 a⟩
    · exact ⟨f.invariant b, h_loc_23280, h_ne_149, f.map_torsion_coordinate_2 b⟩
  · intro w hw
    obtain ⟨hr, hrv, abv_100, h_loc_11716, s, hs, hcomp, trace_bound_of_entry_bounds⟩ := int_109 w hw
    obtain ⟨E, h_mem_2379, h_loc_16184, hE⟩ := exists_small_field_of_two_images a b (jInv_1 W)
    have h_le_3797 : finrank ℚ E ≤ d ^ 2 := hE.trans h_diff_80
    have hbs : b (jInv_1 W) = s (a (jInv_1 W)) := by rw [← hcomp]; rfl
    have hint : w.valuation L (a (jInv_1 W)) ≤ 1 := valuation_le_one_of_order_nonneg_2 h_loc_11716
    have hpos : 0 < finite_place_order w (a (jInv_1 W) - b (jInv_1 W)) := by
      refine finite_place_order_pos_of_valuation_lt_one (sub_ne_zero.2 hab') ?_
      rw [← Valuation.map_neg, neg_sub, hbs]
      exact hs _ hint
    refine ⟨abv_100, h_loc_11716, ?_, ?_, ?_, ⟨f.S s a, ?_, trace_bound_of_entry_bounds, ?_⟩⟩
    · have := order_pos_of_valuation_lt_one_2 (L := L) hr.ne_zero hrv
      have : (0 : ℝ) < finite_place_order w (r w : L) := by exact_mod_cast this
      positivity
    · exact order_bound_of_degree E hr h_le_3797 has_matrix_derivative_at_ratio (sub_mem h_mem_2379 h_loc_16184) hpos
    · intro c hc hcpos
      have h_loc_15537 : c ∈ E := by
        rcases hc with rfl | rfl
        · exact zero_mem E
        · simp
      exact order_bound_of_degree E hr h_le_3797 has_matrix_derivative_at_ratio (sub_mem h_mem_2379 h_loc_15537) hcpos
    · exact valuation_stable_automorphism f.root abv_100 hs (f.det s a)
    · intro k v wed_100
      have hact := f.rep_apply_of_differential_action s a k v
      rw [hcomp] at hact
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hact]
      exact hs _ (local_modular_coordinate_bound f.ι f.root abv_100 (f.invariant a) h_loc_11716 wed_100
        (f.map_torsion_coordinate_2 a k v))
  have global_bound_of_local_estimates : ht (a (jInv_1 W)) = ht (jInv_1 W) := by
    let := a.toAlgebra
    exact height_algebra_map (jInv_1 W)
  have denominator_mul_height_le_prod : ht (b (jInv_1 W)) = ht (jInv_1 W) := by
    let := b.toAlgebra
    exact height_algebra_map (jInv_1 W)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, global_bound_of_local_estimates, denominator_mul_height_le_prod] at hG
  set h_loc_9361 := ∑ w ∈ Z, (finite_place_order w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal) with h_arg_3817
  have hsum : ∑ w ∈ Z, (finite_place_order w (r w : L) : ℝ) / d ^ 2 * log (Ideal.absNorm w.asIdeal) =
      h_loc_9361 / d ^ 2 := by
    rw [h_arg_3817, Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hsum] at hG
  have hP : (0 : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hn : (0 : ℝ) < finrank ℚ L := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L)
  have hD : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have key : h_loc_9361 / finrank ℚ L = (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (h_loc_9361 / d ^ 2) / finrank ℚ L *
      (4 * d ^ 2 / (p : ℝ) ^ (1 / 4 : ℝ)) := by
    field_simp
  rw [key]
  calc _ ≤ 4 * 10 ^ 30 * (ht (jInv_1 W) + ht (jInv_1 W) + log p ^ 3) *
        (4 * d ^ 2 / (p : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
    _ = _ := by ring

end Corollaries_1.SubspaceDegree
