module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.BasisCoordinatesModLift_M36663


@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticOrbit
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArithmeticResidues_1
open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def coordinate_extension_transfer (a q : ℕ) {b : ℕ} (e : mem_of_coordinate_extension D a) (h : mem_of_coordinate_extension D b) : mem_of_coordinate_extension D q :=
  fun k => (((e k).val + a * (h k).val : ℕ) : ZMod q)

def combined_section_coordinates (q : ℕ) {s : ℕ} (w : mem_of_coordinate_extension D s) : mem_of_coordinate_extension D q := fun k => (((w k).val : ℕ) : ZMod q)

theorem slice_recombination_lt_top {a b x y : ℕ} (hx : x < a) (hy : y < b) : x + a * y < a * b := by
  calc x + a * y < a + a * y := Nat.add_lt_add_right hx _
    _ = a * (y + 1) := by ring
    _ ≤ a * b := Nat.mul_le_mul_left _ hy

theorem coordinate_extension_apply_2 {a b q : ℕ} [NeZero a] [NeZero b] (hab : a * b = q) (e : mem_of_coordinate_extension D a) (h : mem_of_coordinate_extension D b) (k : D) :
    (coordinate_extension_transfer (D := D) a q e h k).val = (e k).val + a * (h k).val := by
  unfold coordinate_extension_transfer
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [← hab]
  exact slice_recombination_lt_top (ZMod.val_lt _) (ZMod.val_lt _)

theorem injective_residue_pair_map {a b q : ℕ} [NeZero a] [NeZero b] [NeZero q] (hab : a * b = q) :
    Function.Injective (fun p : mem_of_coordinate_extension D a × mem_of_coordinate_extension D b => coordinate_extension_transfer (D := D) a q p.1 p.2) := by
  rintro ⟨e, h⟩ ⟨e', h'⟩ h_loc_5482
  have wed_100 : ∀ k, (e k).val + a * (h k).val = (e' k).val + a * (h' k).val := fun k => by
    rw [← coordinate_extension_apply_2 hab, ← coordinate_extension_apply_2 hab]
    exact congrArg (fun f => (f k).val) h_loc_5482
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have h1 : ∀ k, (e k).val = (e' k).val := fun k => by
    have := congrArg (· % a) (wed_100 k)
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
    exact this
  have h2 : ∀ k, (h k).val = (h' k).val := fun k => by
    have := congrArg (· / a) (wed_100 k)
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
    exact this
  simp only [Prod.mk.injEq]
  exact ⟨funext fun k => ZMod.val_injective _ (h1 k), funext fun k => ZMod.val_injective _ (h2 k)⟩

def residue_pair_equiv_2 {a b q : ℕ} [NeZero a] [NeZero b] [NeZero q] (hab : a * b = q) : mem_of_coordinate_extension D a × mem_of_coordinate_extension D b ≃ mem_of_coordinate_extension D q :=
  Equiv.ofBijective (fun p => coordinate_extension_transfer a q p.1 p.2) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨injective_residue_pair_map hab, by simp [Fintype.card_prod, ZMod.card, ← mul_pow, hab]⟩)

theorem coordinate_lift_expansion (bs : Module.Basis D ℤ O) {a b q : ℕ} [NeZero a] [NeZero b] (hab : a * b = q)
    (e : mem_of_coordinate_extension D a) (h : mem_of_coordinate_extension D b) : com_125.Field.exists_uniform_adjoint_residual_bound bs (coordinate_extension_transfer a q e h) = com_125.Field.exists_uniform_adjoint_residual_bound bs e + (a : O) * com_125.Field.exists_uniform_adjoint_residual_bound bs h := by
  simp only [com_125.Field.exists_uniform_adjoint_residual_bound, coordinate_extension_apply_2 hab, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [add_smul, mul_smul]
  simp only [zsmul_eq_mul, Int.cast_natCast]

variable {q s a b : ℕ} [NeZero q] [NeZero s] [NeZero a] [NeZero b]

def prime_power_coordinate (haq : a ∣ q) (is_unit_of_invertible_change : a ∣ s) (d : mem_of_coordinate_extension D q) (w : mem_of_coordinate_extension D s) : mem_of_coordinate_extension D a :=
  fun k => ZMod.castHom haq (ZMod a) (d k) + ZMod.castHom is_unit_of_invertible_change (ZMod a) (w k)

theorem zmod_cast_hom_eq_val {n : ℕ} [NeZero n] (h : a ∣ n) (y : ZMod n) :
    ZMod.castHom h (ZMod a) y = ((y.val : ℕ) : ZMod a) := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

def coordinate_reduction_hom (haq : a ∣ q) (is_unit_of_invertible_change : a ∣ s) :
    (mem_of_coordinate_extension D q × mem_of_coordinate_extension D s × mem_of_coordinate_extension D b × mem_of_coordinate_extension D b) →+ (mem_of_coordinate_extension D a × mem_of_coordinate_extension D b × mem_of_coordinate_extension D b × (Unit → mem_of_coordinate_extension D q)) :=
  AddMonoidHom.mk' (fun x => (prime_power_coordinate haq is_unit_of_invertible_change x.1 x.2.1, x.2.2.1, x.2.2.2, fun _ => x.1)) (by
    intro x y
    ext <;> simp [prime_power_coordinate, map_add] <;> abel)

theorem surjective_coordinate_reduction_hom (haq : a ∣ q) (is_unit_of_invertible_change : a ∣ s) : Function.Surjective (coordinate_reduction_hom (D := D) (b := b) haq is_unit_of_invertible_change) := by
  rintro ⟨e, h1, h2, d⟩
  refine ⟨(d (), fun k => Classical.choose (ZMod.castHom_surjective is_unit_of_invertible_change (e k - ZMod.castHom haq _ (d () k))),
    h1, h2), ?_⟩
  show (prime_power_coordinate haq is_unit_of_invertible_change (d ()) _, h1, h2, fun _ => d ()) = (e, h1, h2, d)
  refine Prod.ext (funext fun k => ?_) (Prod.ext rfl (Prod.ext rfl rfl))
  simp only [prime_power_coordinate]
  rw [Classical.choose_spec (ZMod.castHom_surjective is_unit_of_invertible_change (e k - ZMod.castHom haq _ (d () k)))]
  abel

def coordinate_reduction_map (haq : a ∣ q) (is_unit_of_invertible_change : a ∣ s) (π : mem_of_coordinate_extension D b × mem_of_coordinate_extension D b →+ mem_of_coordinate_extension D b) :
    (mem_of_coordinate_extension D q × mem_of_coordinate_extension D s × mem_of_coordinate_extension D b × mem_of_coordinate_extension D b) →+ (mem_of_coordinate_extension D s × mem_of_coordinate_extension D a × mem_of_coordinate_extension D b) :=
  AddMonoidHom.mk' (fun x => (x.2.1, prime_power_coordinate haq is_unit_of_invertible_change x.1 x.2.1, π x.2.2)) (by
    intro x y
    ext <;> simp [prime_power_coordinate, map_add] <;> abel)

theorem surjective_coordinate_reduction_map (haq : a ∣ q) (is_unit_of_invertible_change : a ∣ s) (π : mem_of_coordinate_extension D b × mem_of_coordinate_extension D b →+ mem_of_coordinate_extension D b)
    (hπ : Function.Surjective π) : Function.Surjective (coordinate_reduction_map (D := D) haq is_unit_of_invertible_change π) := by
  rintro ⟨w, e, h⟩
  obtain ⟨hh, rfl⟩ := hπ h
  refine ⟨(fun k => Classical.choose (ZMod.castHom_surjective haq (e k - ZMod.castHom is_unit_of_invertible_change _ (w k))), w, hh), ?_⟩
  show (w, prime_power_coordinate haq is_unit_of_invertible_change _ w, π hh) = (w, e, π hh)
  simp only [Prod.mk.injEq, and_true, true_and]
  funext k
  simp only [prime_power_coordinate]
  rw [Classical.choose_spec (ZMod.castHom_surjective haq (e k - ZMod.castHom is_unit_of_invertible_change _ (w k)))]
  abel

def map_ring_bifiltration_exp_mul_exp : (mem_of_coordinate_extension D q × mem_of_coordinate_extension D s × mem_of_coordinate_extension D b × mem_of_coordinate_extension D b) →+ (mem_of_coordinate_extension D s × mem_of_coordinate_extension D q) :=
  AddMonoidHom.mk' (fun x => (x.2.1, x.1)) (by intro x y; rfl)

theorem surjective_exp_conjugation_map : Function.Surjective (map_ring_bifiltration_exp_mul_exp (D := D) (q := q) (s := s) (b := b)) := by
  rintro ⟨w, d⟩
  exact ⟨(d, w, 0, 0), rfl⟩

def common_divisor_coordinates (haq : a ∣ q) (is_unit_of_invertible_change : a ∣ s) (U : characteristic_locus → mem_of_coordinate_extension D q × mem_of_coordinate_extension D s × mem_of_coordinate_extension D b × mem_of_coordinate_extension D b) : characteristic_locus → mem_of_coordinate_extension D a :=
  fun ω => prime_power_coordinate haq is_unit_of_invertible_change (U ω).1 (U ω).2.1

def combine_residue_coordinates_with_add_hom (haq : a ∣ q) (is_unit_of_invertible_change : a ∣ s) (π : mem_of_coordinate_extension D b × mem_of_coordinate_extension D b →+ mem_of_coordinate_extension D b)
    (U : characteristic_locus → mem_of_coordinate_extension D q × mem_of_coordinate_extension D s × mem_of_coordinate_extension D b × mem_of_coordinate_extension D b) : characteristic_locus → mem_of_coordinate_extension D q :=
  fun ω => coordinate_extension_transfer a q (common_divisor_coordinates haq is_unit_of_invertible_change U ω) (π (U ω).2.2)

def lift_residue_coordinates_2 (haq : a ∣ q) (is_unit_of_invertible_change : a ∣ s) (π : mem_of_coordinate_extension D b × mem_of_coordinate_extension D b →+ mem_of_coordinate_extension D b)
    (U : characteristic_locus → mem_of_coordinate_extension D q × mem_of_coordinate_extension D s × mem_of_coordinate_extension D b × mem_of_coordinate_extension D b) : characteristic_locus → mem_of_coordinate_extension D q :=
  fun ω => combine_residue_coordinates_with_add_hom haq is_unit_of_invertible_change π U ω - combined_section_coordinates q (U ω).2.1

theorem homogeneous_pullback_comparison (bs : Module.Basis D ℤ O) (haq : a ∣ q) (is_unit_of_invertible_change : a ∣ s) (hab : a * b = q)
    {U : characteristic_locus → mem_of_coordinate_extension D q × mem_of_coordinate_extension D s × mem_of_coordinate_extension D b × mem_of_coordinate_extension D b} (hU : siegel_uniformization_1 U)
    (π : mem_of_coordinate_extension D b × mem_of_coordinate_extension D b →+ mem_of_coordinate_extension D b) (hπ : Function.Surjective π) :
    siegel_uniformization_1 (exi_114 (fun ω => (U ω).2.1) (combine_residue_coordinates_with_add_hom haq is_unit_of_invertible_change π U)) ∧
    siegel_uniformization_1 (exi_114 (fun ω => (U ω).2.1) (lift_residue_coordinates_2 haq is_unit_of_invertible_change π U)) ∧
    (∀ ω, com_125.Field.exists_uniform_adjoint_residual_bound bs (combine_residue_coordinates_with_add_hom haq is_unit_of_invertible_change π U ω) = com_125.Field.exists_uniform_adjoint_residual_bound bs (common_divisor_coordinates haq is_unit_of_invertible_change U ω) + (a : O) * com_125.Field.exists_uniform_adjoint_residual_bound bs (π (U ω).2.2)) ∧
    (∀ ω, basis_coordinates_mod bs a (com_125.Field.exists_uniform_adjoint_residual_bound bs (U ω).1) = basis_coordinates_mod bs a (com_125.Field.exists_uniform_adjoint_residual_bound bs (lift_residue_coordinates_2 haq is_unit_of_invertible_change π U ω))) ∧
    thi_100 (fun ω => com_125.Field.exists_uniform_adjoint_residual_bound bs (combine_residue_coordinates_with_add_hom haq is_unit_of_invertible_change π U ω) ≠ com_125.Field.exists_uniform_adjoint_residual_bound bs (U ω).2.1 + 1 * com_125.Field.exists_uniform_adjoint_residual_bound bs (lift_residue_coordinates_2 haq is_unit_of_invertible_change π U ω)) ≤
      Fintype.card D * s / q := by
  have h0 : siegel_uniformization_1 (fun ω => ((U ω).2.1, common_divisor_coordinates haq is_unit_of_invertible_change U ω, π (U ω).2.2)) :=
    siegel_uniformization_1.comp hU (prime_condition_of_surjective (coordinate_reduction_map haq is_unit_of_invertible_change π) (surjective_coordinate_reduction_map haq is_unit_of_invertible_change π hπ))
  have hi : siegel_uniformization_1 (exi_114 (fun ω => (U ω).2.1) (combine_residue_coordinates_with_add_hom haq is_unit_of_invertible_change π U)) :=
    siegel_uniformization_comp_equiv h0 ((Equiv.refl _).prodCongr (residue_pair_equiv_2 hab))
  have hii : siegel_uniformization_1 (exi_114 (fun ω => (U ω).2.1) (lift_residue_coordinates_2 haq is_unit_of_invertible_change π U)) :=
    siegel_uniformization_comp_equiv hi (Equiv.prodShear (Equiv.refl _) fun w => Equiv.subRight (combined_section_coordinates q w))
  refine ⟨hi, hii, fun ω => coordinate_lift_expansion bs hab _ _, fun ω => ?_, ?_⟩
  · rw [basis_coordinates_mod_lift_1, basis_coordinates_mod_lift_1]
    funext k
    rw [← zmod_cast_hom_eq_val haq, ← zmod_cast_hom_eq_val haq]
    have e1 : ZMod.castHom haq (ZMod a) (lift_residue_coordinates_2 haq is_unit_of_invertible_change π U ω k) =
        ZMod.castHom haq (ZMod a) (combine_residue_coordinates_with_add_hom haq is_unit_of_invertible_change π U ω k) - ZMod.castHom is_unit_of_invertible_change (ZMod a) ((U ω).2.1 k) := by
      show ZMod.castHom haq (ZMod a) (combine_residue_coordinates_with_add_hom haq is_unit_of_invertible_change π U ω k - combined_section_coordinates q (U ω).2.1 k) = _
      rw [map_sub, zmod_cast_hom_eq_val is_unit_of_invertible_change]
      congr 1
      exact map_natCast _ _
    have e2 : ZMod.castHom haq (ZMod a) (combine_residue_coordinates_with_add_hom haq is_unit_of_invertible_change π U ω k) = common_divisor_coordinates haq is_unit_of_invertible_change U ω k := by
      show ZMod.castHom haq (ZMod a)
        ((((common_divisor_coordinates haq is_unit_of_invertible_change U ω k).val + a * ((π (U ω).2.2) k).val : ℕ) : ZMod q)) = _
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    rw [e1, e2]
    simp only [common_divisor_coordinates, prime_power_coordinate]
    abel
  · obtain ⟨-, h_loc_14607, hind⟩ := uniform_pair_iff.1 hii
    have key := com_125.Field.modular_shift_error_bound bs h_loc_14607 (t := fun ω => com_125.Field.exists_uniform_adjoint_residual_bound bs (U ω).2.1)
      (hind.symm.mono (fun ω ω' h => h) (fun ω ω' h => congrArg (com_125.Field.exists_uniform_adjoint_residual_bound bs) h))
      (B := s) (fun ω => basis_coordinate_size_le_1 bs _)
    refine le_trans (le_of_eq ?_) key
    refine frame_matrix_congr fun ω => ?_
    have h_loc_20222 : translate_coordinates bs (lift_residue_coordinates_2 haq is_unit_of_invertible_change π U ω) (com_125.Field.exists_uniform_adjoint_residual_bound bs (U ω).2.1) = combine_residue_coordinates_with_add_hom haq is_unit_of_invertible_change π U ω := by
      funext k
      simp only [translate_coordinates, basis_coordinates_mod_lift_1, Pi.add_apply, lift_residue_coordinates_2, Pi.sub_apply, combined_section_coordinates, sub_add_cancel]
    rw [h_loc_20222, one_mul, add_comm (com_125.Field.exists_uniform_adjoint_residual_bound bs (U ω).2.1)]

end ArithmeticResidues_1

open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels in
theorem valuation_comparison_of_linear_forms : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (a : galois_weight_type L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → galois_weight_type.power_series_evaluation_condition E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.RelativeDifferentialPointData m r E.top →
      ∃ (D D₁ D₂ A₁ A₂ : characteristic_locus → mem_of_coordinate_extension E.w.D E.top) (W : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count E.υ))
        (Ê : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) (H₁ H₂ : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)),
        siegel_uniformization_1 (fun ω => (Ê ω, H₁ ω, H₂ ω, fun _ : Unit => D ω)) ∧ siegel_uniformization_1 A₁ ∧ siegel_uniformization_1 A₂ ∧
        thi_100 (fun ω => E.w.conjugate_integer_family 1 A₁ ω ≠ E.w.conjugate_integer_family 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.conjugate_integer_family 1 H₁ ω) ≤ E.sc.τ / 4 ∧
        thi_100 (fun ω => E.w.conjugate_integer_family 1 A₂ ω ≠ E.w.conjugate_integer_family 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.conjugate_integer_family 1 H₂ ω) ≤ E.sc.τ / 4 ∧
        siegel_uniformization_1 D ∧ siegel_uniformization_1 (exi_114 W D) ∧ siegel_uniformization_1 (exi_114 W D₁) ∧ siegel_uniformization_1 (exi_114 W D₂) ∧
        thi_100 (fun ω => E.exists_residue_specialization r D ω ≠ E.exists_residue_specialization r D₁ ω) ≤ E.sc.τ / 8 ∧
        thi_100 (fun ω => E.exists_residue_specialization r D ω ≠ E.exists_residue_specialization r D₂ ω) ≤ E.sc.τ / 8 ∧
        thi_100 (fun ω => E.w.conjugate_integer_family 1 A₁ ω ≠ E.w.conjugate_integer_family 1 W ω + 1 * E.w.conjugate_integer_family 1 D₁ ω) ≤ E.sc.τ / 8 ∧
        thi_100 (fun ω => E.w.conjugate_integer_family 1 A₂ ω ≠ E.w.conjugate_integer_family 1 W ω + 1 * E.w.conjugate_integer_family 1 D₂ ω) ≤ E.sc.τ / 8 := by
  classical
  refine ⟨1, ?_⟩
  intro E hE m r a _ _ _ _ _ hS
  have hP1 : 1 < E.P := lt_of_lt_of_le (by norm_num) E.five_le_of_matrix_bound
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : r + E.υ * 2 ≤ ⌈E.Z ^ 5⌉₊ := by
    have h : E.P ^ r * E.Υ ^ 2 ≤ E.top := hS.2.1
    simp only [BlowupSequenceOpenCover.Υ, BlowupSequenceOpenCover.top] at h
    rw [← pow_mul, ← pow_add] at h
    exact (Nat.pow_le_pow_iff_right hP1).1 h
  have haq : E.P ^ r ∣ E.top := pow_dvd_pow _ (by omega)
  have is_unit_of_invertible_change : E.P ^ r ∣ E.slice_count E.υ := pow_dvd_pow _ (by omega)
  have hab : E.P ^ r * E.slice_count r = E.top := by
    simp only [BlowupSequenceOpenCover.slice_count, BlowupSequenceOpenCover.top]
    rw [← pow_add]
    congr 1
    omega
  have h_loc_8848 : E.slice_count E.υ * E.Υ = E.top := by
    simp only [BlowupSequenceOpenCover.slice_count, BlowupSequenceOpenCover.top, BlowupSequenceOpenCover.Υ]
    rw [← pow_add]
    congr 1
    omega
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ (by omega)⟩
  obtain ⟨U, -, -, hU, -⟩ := Ari_102.PrimeLocalAnalysis.finsupp_dual_coordinate_relation
    (mem_of_coordinate_extension E.w.D E.top × mem_of_coordinate_extension E.w.D (E.slice_count E.υ) × mem_of_coordinate_extension E.w.D (E.slice_count r) × mem_of_coordinate_extension E.w.D (E.slice_count r)) ∅
  obtain ⟨hA1, hD1, h_arg_7009, h_loc_21614, hw1⟩ :=
    ArithmeticResidues_1.homogeneous_pullback_comparison (E.w.is_transcendence_basis_sum_elim 1) haq is_unit_of_invertible_change hab hU (AddMonoidHom.fst _ _) Prod.fst_surjective
  obtain ⟨hA2, analytic_norm_bound_eq, h_arg_458, h_loc_11674, exists_norm_reduction⟩ :=
    ArithmeticResidues_1.homogeneous_pullback_comparison (E.w.is_transcendence_basis_sum_elim 1) haq is_unit_of_invertible_change hab hU (AddMonoidHom.snd _ _) Prod.snd_surjective
  have h_loc_7224 : siegel_uniformization_1 (exi_114 (fun ω => (U ω).2.1) (fun ω => (U ω).1)) :=
    siegel_uniformization_1.comp hU (prime_condition_of_surjective ArithmeticResidues_1.map_ring_bifiltration_exp_mul_exp ArithmeticResidues_1.surjective_exp_conjugation_map)
  have hτ := E.sc.tau_pos
  obtain ⟨⟨⟨-, h_mem_1684⟩, -, -, h_loc_22088, h_le_5813, -⟩, -⟩ := E.log_terms_le_fractional_powers
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_loc_22210 : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have hβ : E.sc.T ≤ E.g.β :=
    le_trans (by simpa using pow_le_pow_right₀ pol_110 hE.1) h_loc_22088
  have h_loc_8098 : (1 : ℝ) ≤ E.g.β * E.sc.T := by nlinarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (by simpa using pow_le_pow_right₀ h_loc_8098 hE.1) h_le_5813
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    exact_mod_cast (Nat.lt_pow_self hP1).le
  have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
  have h_loc_24193 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by linarith [E.pow_le]
  have h_loc_15369 : 1 ≤ E.sc.τ * E.g.β := by
    have h_ne_zero_1056 : 0 < E.g.β := by linarith
    have := mul_le_mul_of_nonneg_right h_mem_1684 h_ne_zero_1056.le
    rwa [inv_mul_cancel₀ h_ne_zero_1056.ne'] at this
  have h_le_468 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.lower_scale_sq_le_prime_pow
    simpa [BlowupSequenceOpenCover.Υ] using this
  have h_loc_9582 : 8 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
    have h_le_7657 : 8 ≤ E.sc.lo := by nlinarith
    have h1 : E.sc.T ≤ E.sc.τ * (E.g.β * E.sc.T) := by nlinarith
    have h2 : E.sc.T * E.sc.lo ≤ E.sc.τ * E.sc.lo ^ 2 := by nlinarith
    nlinarith
  have hbound : (Fintype.card E.w.D : ℝ) * (E.slice_count E.υ : ℕ) / (E.top : ℕ) ≤ E.sc.τ / 8 := by
    have hs0 : (0 : ℝ) < (E.slice_count E.υ : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hq : ((E.top : ℕ) : ℝ) = (E.slice_count E.υ : ℕ) * (E.Υ : ℕ) := by rw [← h_loc_8848]; push_cast; ring
    have tan_101 : (0 : ℝ) < (E.top : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    rw [div_le_iff₀ tan_101, hq]
    nlinarith [mul_le_mul_of_nonneg_left h_loc_9582 hs0.le]
  refine ⟨fun ω => (U ω).1, ArithmeticResidues_1.lift_residue_coordinates_2 haq is_unit_of_invertible_change (AddMonoidHom.fst _ _) U,
    ArithmeticResidues_1.lift_residue_coordinates_2 haq is_unit_of_invertible_change (AddMonoidHom.snd _ _) U, ArithmeticResidues_1.combine_residue_coordinates_with_add_hom haq is_unit_of_invertible_change (AddMonoidHom.fst _ _) U,
    ArithmeticResidues_1.combine_residue_coordinates_with_add_hom haq is_unit_of_invertible_change (AddMonoidHom.snd _ _) U, fun ω => (U ω).2.1, ArithmeticResidues_1.common_divisor_coordinates haq is_unit_of_invertible_change U,
    fun ω => (U ω).2.2.1, fun ω => (U ω).2.2.2,
    siegel_uniformization_1.comp hU (prime_condition_of_surjective (ArithmeticResidues_1.coordinate_reduction_hom haq is_unit_of_invertible_change) (ArithmeticResidues_1.surjective_coordinate_reduction_hom haq is_unit_of_invertible_change)),
    uniformization_right hA1, uniformization_right hA2, ?_, ?_, uniformization_right h_loc_7224, h_loc_7224, hD1, analytic_norm_bound_eq, ?_, ?_,
    hw1.trans hbound, exists_norm_reduction.trans hbound⟩
  · rw [measure_eq_zero_of_forall_not fun ω h => h (h_arg_7009 ω)]; positivity
  · rw [measure_eq_zero_of_forall_not fun ω h => h (h_arg_458 ω)]; positivity
  · rw [measure_eq_zero_of_forall_not fun ω h => h (h_loc_21614 ω)]; positivity
  · rw [measure_eq_zero_of_forall_not fun ω h => h (h_loc_11674 ω)]; positivity

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticOrbit

end
