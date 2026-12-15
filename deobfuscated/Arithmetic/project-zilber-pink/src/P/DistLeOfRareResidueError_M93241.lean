module
public import P.HomogeneousSpanEqCoreRelation_M00286
public import P.UniformFamilyIntegralBound_M08896
public import P.PrimeFamilyEstimate_M49943
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.ConeOfNonnegativeFamily_M90789
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836
public import P.MatrixFamilyPairingComm_M10674

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem nonnegative_family_bound_zero_1 (n : ℕ) : nonnegative_function_family_bound n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem frame_matrix_mul_apply_mono {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B :=
  measureReal_mono fun o ho => h o ho

theorem uniform_comp_injective {τ : Type} [Fintype τ] [DecidableEq τ] {m : ℕ} [NeZero m] {i : τ → σ}
    (hi : Function.Injective i) {E : σ → characteristic_locus → ZMod m} (hE : siegel_uniformization_1 fun o α => E α o) :
    siegel_uniformization_1 fun o β => E (i β) o := by
  let f : (σ → ZMod m) →+ (τ → ZMod m) :=
    { toFun := fun x β => x (i β), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y =>
    ⟨Function.extend i y 0, funext fun β => hi.extend_apply y 0 β⟩
  exact hE.comp (prime_condition_of_surjective f hf)

theorem uniformization_family {m : ℕ} [NeZero m] {E : σ → characteristic_locus → ZMod m} (hE : siegel_uniformization_1 fun o α => E α o) (α : σ) :
    siegel_uniformization_1 (E α) :=
  (joint_iff_marginals_and_independence.mp hE).1 α

theorem prime_power_reduction_eq_cast_hom {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) (x : ZMod ((P : ℕ) ^ n)) :
    dist_le_of_rare_residue_error (P : ℕ) j x = ZMod.castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j)) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]; rfl

theorem reduce_nat_cast_prime_power {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) (z : ℤ) :
    dist_le_of_rare_residue_error (P : ℕ) j ((z : ZMod ((P : ℕ) ^ n))) = (z : ZMod ((P : ℕ) ^ j)) := by
  rw [prime_power_reduction_eq_cast_hom hjn, map_intCast]

theorem uniform_reduce_prime_power {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)}
    (hE : siegel_uniformization_1 fun o α => E α o) : siegel_uniformization_1 fun o α => dist_le_of_rare_residue_error (P : ℕ) j (E α o) := by
  let g := ZMod.castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j))
  let f : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ j)) :=
    { toFun := fun x α => g (x α), map_zero' := by ext; simp, map_add' := fun _ _ => by ext; simp }
  have hf : Function.Surjective f := fun y =>
    ⟨fun α => (ZMod.ringHom_surjective g (y α)).choose,
      funext fun α => (ZMod.ringHom_surjective g (y α)).choose_spec⟩
  have := hE.comp (prime_condition_of_surjective f hf)
  have e : (fun o α => dist_le_of_rare_residue_error (P : ℕ) j (E α o)) = f ∘ fun o α => E α o := by
    funext o α; exact prime_power_reduction_eq_cast_hom hjn _
  rw [e]; exact this

theorem prime_power_residue_condition_1.dist_le_of_rare_residue_error {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {t : ℝ} {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)}
    {V : σ → characteristic_locus → ℤ} (h : prime_power_residue_condition_1 t E V) : prime_power_residue_condition_1 t (fun α o => dist_le_of_rare_residue_error (P : ℕ) j (E α o)) V := by
  refine ⟨uniform_reduce_prime_power hjn h.1, fun α => le_trans ?_ (h.2 α)⟩
  refine frame_matrix_mul_apply_mono fun o hA hB => hA ?_
  simp only [derivation_residue_set] at hB ⊢
  rw [hB]; exact reduce_nat_cast_prime_power hjn _

theorem FlatUltrafilterModel.homogeneous_span_truncate (w : FlatUltrafilterModel) (P : Nat.Primes) {j n : ℕ} (hjn : j ≤ n) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, nonnegative_function_family_bound j (a α)) {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o α => E α o) :
    w.homogeneous_mem_span_of_degree_gt P n a E = w.homogeneous_mem_span_of_degree_gt P j a (fun α o => dist_le_of_rare_residue_error (P : ℕ) j (E α o)) := by
  unfold FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt
  congr 1
  funext α
  unfold FlatUltrafilterModel.con_100
  split_ifs with h
  · exact congrArg _ (Cone.filtration_sum_descends (w.sys P h) (ha α) hjn (uniformization_family hE α)).2
  · rfl

end com_125
