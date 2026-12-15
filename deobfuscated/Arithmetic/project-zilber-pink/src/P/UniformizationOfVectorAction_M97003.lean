module
public import P.CoordinateLiftMulVec_M39079
public import P.UniformizationRowSum_M31066
public import P.FinitePolynomialSystemEstimate_M25480
public import P.EventFunctionalMono_M01722

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1.GaloisMeasures_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
  {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)] (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100)

def right_residue_coordinate (θ : h_arg_10458) : mem_of_coordinate_extension w.D (Alg_100 (.inr integer_index_set.j)) :=
  open Classical in if h : ∃ o, integer_index_set.T₁ o = θ then integer_index_set.U (.inr integer_index_set.j) h.choose else 0

theorem measure_first_transform (o : characteristic_locus) : right_residue_coordinate integer_index_set (integer_index_set.T₁ o) = integer_index_set.U (.inr integer_index_set.j) o := by
  have h : ∃ o', integer_index_set.T₁ o' = integer_index_set.T₁ o := ⟨o, rfl⟩
  unfold right_residue_coordinate
  rw [dif_pos h]
  exact integer_index_set.random_variable_refl integer_index_set.j _ _ h.choose_spec

def scaled_right_residue_coordinates (v : ℤ) (θ : h_arg_11094 × h_arg_10458) : mem_of_coordinate_extension w.D N :=
  basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N ((v : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (right_residue_coordinate integer_index_set θ.2))

theorem integer_index_measure_bound (v : ℤ) : complex_vector_action integer_index_set v = fun o => integer_index_set.X o + scaled_right_residue_coordinates integer_index_set v (integer_index_set.T₀ o, integer_index_set.T₁ o) := by
  funext o
  simp only [complex_vector_action, FlatUltrafilterModel.galois_translate, translate_coordinates, scaled_right_residue_coordinates, FlatUltrafilterModel.conjugate_integer_family, measure_first_transform]

theorem uniformization_of_vector_action (v : ℤ) : siegel_uniformization_1 (complex_vector_action integer_index_set v) := by
  have h : siegel_uniformization_1 (exi_114 integer_index_set.X fun o => (integer_index_set.T₀ o, integer_index_set.T₁ o)) := integer_index_set.eventually_norm_sub_fderiv_le_second_variable
  rw [integer_index_measure_bound]
  exact (h.siegel_uniformization_add_right_function (scaled_right_residue_coordinates integer_index_set v)).exists_level_three_translate

theorem basis_coordinate_size_mul_le_1 {D O : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (v : ℤ) {k : ℕ} (wed_100 : |v| ≤ (k : ℤ) + 2) (x : mem_of_coordinate_extension D q) :
    basis_coordinate_size b ((v : O) * exists_uniform_adjoint_residual_bound b x) ≤ (k + 2) * q := by
  unfold basis_coordinate_size
  refine Finset.sup_le fun i _ => ?_
  have hrep : b.repr ((v : O) * exists_uniform_adjoint_residual_bound b x) i = v * ((x i).val : ℤ) := by
    rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul, exists_uniform_adjoint_residual_bound, b.repr_sum_self]
  rw [hrep, Int.natAbs_mul, Int.natAbs_natCast]
  have h0 : (v.natAbs : ℤ) ≤ k + 2 := by rw [Int.natCast_natAbs]; exact wed_100
  have h1 : v.natAbs ≤ k + 2 := by omega
  have h2 : (x i).val ≤ q := (ZMod.val_lt (x i)).le
  exact Nat.mul_le_mul h1 h2

theorem integer_coordinate_card_bound (v : ℤ) {k : ℕ} (wed_100 : |v| ≤ (k : ℤ) + 2) :
    thi_100 (fun o => w.conjugate_integer_family 1 (complex_vector_action integer_index_set v) o ≠ w.conjugate_integer_family 1 integer_index_set.X o + (v : 𝓞 L) * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o) ≤
      Fintype.card w.D * ((((k + 2) * Alg_100 (.inr integer_index_set.j) : ℕ)) : ℝ) / N := by
  have h : siegel_uniformization_1 (exi_114 integer_index_set.X fun o => (integer_index_set.T₀ o, integer_index_set.T₁ o)) := integer_index_set.eventually_norm_sub_fderiv_le_second_variable
  have hi : Indep integer_index_set.X fun o => (v : 𝓞 L) * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o := by
    refine ResidueSums.indep_of_observable_relation h.alg_100 fun o o' h_loc_22284 => ?_
    have h1 : integer_index_set.T₁ o = integer_index_set.T₁ o' := congrArg Prod.snd h_loc_22284
    have h2 := integer_index_set.random_variable_refl integer_index_set.j o o' h1
    simp only [FlatUltrafilterModel.conjugate_integer_family, h2]
  exact modular_shift_error_bound (w.is_transcendence_basis_sum_elim 1) h.exists_level_three_translate hi fun o => basis_coordinate_size_mul_le_1 (w.is_transcendence_basis_sum_elim 1) v wed_100 _

end com_125.Field.Quantitative_1.GaloisMeasures_2
