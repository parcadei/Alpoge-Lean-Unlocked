module
public import P.ResidueSpecializationApply_M58901
public import P.ResidueSpecializationApply_M88676

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasureFamilies
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def nested_option_cases {ι : Type} (n746359 power_bounds_of_rank_le quadratic_terms_le_exp_bound : ℕ) : Option (Option ι) → ℕ
  | none => n746359
  | some none => power_bounds_of_rank_le
  | some (some _) => quadratic_terms_le_exp_bound

instance nested_index_ne_zero {ι : Type} {n746359 power_bounds_of_rank_le quadratic_terms_le_exp_bound : ℕ} [NeZero n746359] [NeZero power_bounds_of_rank_le] [NeZero quadratic_terms_le_exp_bound] :
    ∀ i : Option (Option ι), NeZero (nested_option_cases n746359 power_bounds_of_rank_le quadratic_terms_le_exp_bound i)
  | none => ‹_›
  | some none => ‹_›
  | some (some _) => ‹_›

def extended_coordinate_family {D ι : Type} {n746359 power_bounds_of_rank_le quadratic_terms_le_exp_bound : ℕ} (U : characteristic_locus → mem_of_coordinate_extension D n746359) (Y : characteristic_locus → mem_of_coordinate_extension D power_bounds_of_rank_le) (T : ι → characteristic_locus → mem_of_coordinate_extension D quadratic_terms_le_exp_bound) :
    ∀ i : Option (Option ι), characteristic_locus → mem_of_coordinate_extension D (nested_option_cases n746359 power_bounds_of_rank_le quadratic_terms_le_exp_bound i)
  | none => U
  | some none => Y
  | some (some z) => T z

def extension_product_equiv (D ι : Type) (n746359 power_bounds_of_rank_le quadratic_terms_le_exp_bound : ℕ) :
    (mem_of_coordinate_extension D n746359 × mem_of_coordinate_extension D power_bounds_of_rank_le × (ι → mem_of_coordinate_extension D quadratic_terms_le_exp_bound)) ≃ ∀ i : Option (Option ι), mem_of_coordinate_extension D (nested_option_cases n746359 power_bounds_of_rank_le quadratic_terms_le_exp_bound i) where
  toFun p i := match i with
    | none => p.1
    | some none => p.2.1
    | some (some z) => p.2.2 z
  invFun c := (c none, c (some none), fun z => c (some (some z)))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ | _ <;> rfl

theorem galois_coordinate_relation {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι] {n746359 power_bounds_of_rank_le quadratic_terms_le_exp_bound : ℕ}
    [NeZero n746359] [NeZero power_bounds_of_rank_le] [NeZero quadratic_terms_le_exp_bound] (U : characteristic_locus → mem_of_coordinate_extension D n746359) (Y : characteristic_locus → mem_of_coordinate_extension D power_bounds_of_rank_le) (T : ι → characteristic_locus → mem_of_coordinate_extension D quadratic_terms_le_exp_bound)
    (h : siegel_uniformization_1 fun ω => (U ω, Y ω, fun z => T z ω)) : siegel_uniformization_1 fun ω i => extended_coordinate_family U Y T i ω := by
  have h' := siegel_uniformization_comp_equiv h (extension_product_equiv D ι n746359 power_bounds_of_rank_le quadratic_terms_le_exp_bound)
  convert h' using 2 with ω
  funext i
  rcases i with _ | _ | _ <;> rfl

theorem cast_hom_nat_cast_val {n N : ℕ} [NeZero n] (d : n ∣ N) (y : ZMod n) :
    ZMod.castHom d (ZMod n) ((y.val : ℕ) : ZMod N) = y := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem witt_family_comparison (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] {measure_element log_growth_bound_1 exponential_growth_index : ℕ}
    [NeZero measure_element] [NeZero log_growth_bound_1] [NeZero exponential_growth_index] (X : characteristic_locus → mem_of_coordinate_extension E.w.D measure_element) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D log_growth_bound_1)
    (H H' : characteristic_locus → mem_of_coordinate_extension E.w.D exponential_growth_index) (T : ι → characteristic_locus → mem_of_coordinate_extension E.w.D log_growth_bound_1)
    (hU : siegel_uniformization_1 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    siegel_uniformization_1 fun ω => (E.add_residue_representatives X Y ω, Y ω, fun z => T z ω) := by
  let e : ((mem_of_coordinate_extension E.w.D measure_element × mem_of_coordinate_extension E.w.D log_growth_bound_1 × mem_of_coordinate_extension E.w.D exponential_growth_index × (ι → mem_of_coordinate_extension E.w.D log_growth_bound_1)) × mem_of_coordinate_extension E.w.D exponential_growth_index) ≃
      ((mem_of_coordinate_extension E.w.D measure_element × mem_of_coordinate_extension E.w.D log_growth_bound_1 × (ι → mem_of_coordinate_extension E.w.D log_growth_bound_1)) × (mem_of_coordinate_extension E.w.D exponential_growth_index × mem_of_coordinate_extension E.w.D exponential_growth_index)) :=
    { toFun := fun p => ((fun j => p.1.1 j + (((p.1.2.1 j).val : ℕ) : ZMod measure_element), p.1.2.1, p.1.2.2.2),
        (p.1.2.2.1, p.2))
      invFun := fun p => ((fun j => p.1.1 j - (((p.1.2.1 j).val : ℕ) : ZMod measure_element), p.1.2.1, p.2.1, p.1.2.2), p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h := siegel_uniformization_comp_equiv hU e
  exact siegel_uniformization_fst_of_prod_1 (E' := fun ω => (e ((X ω, Y ω, H ω, fun z => T z ω), H' ω)).2) h

theorem witt_prime_power_reduction (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (twisted_real_part_cosine_bound : r ≤ e)
    (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
    (H H' : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
    (hU : siegel_uniformization_1 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    siegel_uniformization_1 fun ω => (E.add_residue_representatives X Y ω,
      E.add_residue_representatives (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.add_residue_representatives X Y) ω, fun z => T z ω) := by
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have d : E.P ^ e ∣ E.P ^ e * E.Υ ^ 2 := Dvd.intro _ rfl
  let Y₀ : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e) := fun ω j => ZMod.castHom d _ (-(X ω j))
  have key : ∀ (x : ZMod (E.P ^ e * E.Υ ^ 2)) (y : ZMod (E.P ^ e)),
      ZMod.castHom d _ (-x) + ZMod.castHom d _ (x + ((y.val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))) = y := by
    intro x y
    rw [map_add, map_neg, cast_hom_nat_cast_val d]
    abel
  let e₂ : ((mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × mem_of_coordinate_extension E.w.D (E.P ^ e) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
        (ι → mem_of_coordinate_extension E.w.D (E.P ^ e))) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ≃
      ((mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × mem_of_coordinate_extension E.w.D (E.P ^ e) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
        (ι → mem_of_coordinate_extension E.w.D (E.P ^ e))) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) :=
    { toFun := fun p => ((fun j => p.1.1 j + (((p.1.2.1 j).val : ℕ) : ZMod _),
          fun j => ZMod.castHom d _ (-(p.1.1 j)), p.2, p.1.2.2.2), p.1.2.2.1)
      invFun := fun p =>
        ((fun j => p.1.1 j - (((p.1.2.1 j + ZMod.castHom d _ (p.1.1 j)).val : ℕ) : ZMod _),
          fun j => p.1.2.1 j + ZMod.castHom d _ (p.1.1 j), p.2, p.1.2.2.2), p.1.2.2.1)
      left_inv := fun p => by
        obtain ⟨⟨x, y, h, t⟩, h'⟩ := p
        simp only [key, add_sub_cancel_right]
      right_inv := fun p => by
        obtain ⟨⟨u, w, h, t⟩, h'⟩ := p
        have hw : (fun j => ZMod.castHom d _ (-(u j - (((w j + ZMod.castHom d _ (u j)).val : ℕ) : ZMod _)))) = w := by
          funext j
          rw [neg_sub, map_sub, cast_hom_nat_cast_val d]
          abel
        simp only [sub_add_cancel, hw] }
  have h₁ := siegel_uniformization_comp_equiv hU e₂
  have h₂ : siegel_uniformization_1 fun ω => (E.add_residue_representatives X Y ω, Y₀ ω, H' ω, fun z => T z ω) :=
    siegel_uniformization_fst_of_prod_1 (E' := fun ω => (e₂ ((X ω, Y ω, H ω, fun z => T z ω), H' ω)).2) h₁
  have h₃ := FieldDensityBounds.witt_coordinate_extension_estimate_1 E r e (E.add_residue_representatives X Y) Y₀ H' T twisted_real_part_cosine_bound h₂
  have hr : E.combine_residues_mod_target r Y₀ H' (E.P ^ e * E.Υ ^ 4) = E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4) := by
    have bounded_complexity_of_uniform_implication : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ twisted_real_part_cosine_bound
    have hres : E.exists_residue_specialization r Y₀ = E.exists_residue_specialization r (fun ω j => -X ω j) := by
      have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
      funext o j
      rw [residue_specialization_eq_cast_hom E r bounded_complexity_of_uniform_implication, residue_specialization_eq_cast_hom E r (bounded_complexity_of_uniform_implication.trans d)]
      simp only [Y₀]
      rw [← RingHom.comp_apply, ZMod.castHom_comp]
    funext ω j
    show (((E.exists_residue_specialization r Y₀ ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
      (((E.exists_residue_specialization r (fun ω j => -X ω j) ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    rw [hres]
  rw [hr] at h₃
  exact h₃

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasureFamilies

end
