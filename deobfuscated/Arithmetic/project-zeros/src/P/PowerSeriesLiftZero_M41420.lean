module

public import P.BilinearOperationBound_M26065
public import P.ResidueMeasureOfGalois_M86618
public import P.LocalExponentSumSubCorrection_M52190
public import P.ThetaSignedValueReindex_M95471

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Full_1.PrimeMatrixReduction

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1
open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

theorem power_series_lift_zero_1 {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : exists_unique_power_series_lift (0 : R) Z = Z := by
  funext i
  simp only [exists_unique_power_series_lift, scalar_step_matrix, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hli) with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp

theorem is_unit_choose_prime_pow {p : ℕ} (hp : p.Prime) (n : ℕ) {j k : ℕ} (hkj : k ≤ j) (h_le_639 : j < p) :
    IsUnit ((j.choose k : ℕ) : ZMod (p ^ n)) := by
  rw [ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  have hc : j.choose k ∣ j.factorial :=
    ⟨k.factorial * (j - k).factorial, by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hkj]⟩
  have := (Nat.Prime.dvd_factorial hp).1 (hd.trans hc)
  omega

def coefficient_add_hom (r k m : ℕ) (R : Type*) [CommRing R] : (Unit × Fin (r + 1) → R) →+ (Fin (m + 1) → R) :=
  AddMonoidHom.mk' (fun x => IsSaturated_1.fg_adjoin_and_is_transcendence_basis r k m (fun l => x ((), l))) (fun a b => by
    funext i
    simp only [IsSaturated_1.fg_adjoin_and_is_transcendence_basis, Pi.add_apply]
    split_ifs <;> ring)

theorem surjective_of_degree_lt_prime {p : ℕ} (hp : p.Prime) (n : ℕ) {r k m : ℕ} (uniform_intermediate_valuation_condition_1 : m + k = r) (hrp : r < p) :
    Function.Surjective (coefficient_add_hom r k m (ZMod (p ^ n))) := by
  intro t
  let t' : Fin (r + 1) → ZMod (p ^ n) := fun j =>
    if h : k ≤ (j : ℕ) ∧ (j : ℕ) - k ≤ m then t ⟨(j : ℕ) - k, by omega⟩ else 0
  refine ⟨fun x => Ring.inverse (((x.2 : ℕ).choose k : ℕ) : ZMod (p ^ n)) * t' x.2, ?_⟩
  funext l
  have hl := l.isLt
  simp only [coefficient_add_hom, AddMonoidHom.mk'_apply, IsSaturated_1.fg_adjoin_and_is_transcendence_basis]
  rw [dif_pos (by omega : (l : ℕ) + k ≤ r)]
  rw [← mul_assoc, Ring.mul_inverse_cancel _ (is_unit_choose_prime_pow (j := (l : ℕ) + k) (k := k) hp n (by omega) (by omega)), one_mul]
  simp only [t']
  rw [dif_pos ⟨by first | omega | simp, by first | omega | (simp; omega)⟩]
  congr 1
  ext
  simp

theorem sign_order_observable_bound {w : com_125.FlatUltrafilterModel} {n r m k : ℕ} (uniform_intermediate_valuation_condition_1 : m + k = r) {P : Nat.Primes} [Fact (P : ℕ).Prime]
    (h7 : 7 ≤ (P : ℕ)) (h_loc_13194 : r < (P : ℕ)) {a : SignOrderData m} (ha : sign_order_condition_1 n a)
    {y : (characteristic_locus → Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F} {δ : ℝ}
    (h : observable_family_close δ (com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n a) y) :
    observable_family_close δ (residue_field_value (w := w) n (IsSaturated_1.finite_relation_data_of_height_bound r k a) P) fun E => y fun o i => IsSaturated_1.fg_adjoin_and_is_transcendence_basis r k m (fun l => E o ((), l)) i := by
  unfold observable_family_close at h ⊢
  intro E E' h_loc_17983
  have hP : (P : ℕ).Prime := P.prop
  obtain ⟨hE, -, -⟩ := uniform_pair_iff.1 h_loc_17983
  let residue_fiber_transform : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) →+
      (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    AddMonoidHom.mk' (fun x => x.1 + x.2) (fun a b => by simp only [Prod.fst_add, Prod.snd_add]; abel)
  have h_le_8393 : Function.Surjective residue_fiber_transform := fun x => ⟨(x, 0), by simp [residue_fiber_transform]⟩
  have hsum : siegel_uniformization_1 (fun ω => E ω + E' ω) := siegel_uniformization_1.comp h_loc_17983 (prime_condition_of_surjective residue_fiber_transform h_le_8393)
  let log_104 : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f i => f ((), i), invFun := fun g x => g x.2,
      left_inv := fun f => by funext x; rfl, right_inv := fun g => rfl }
  have key : ∀ F : characteristic_locus → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n), siegel_uniformization_1 F →
      residue_field_value (w := w) n (IsSaturated_1.finite_relation_data_of_height_bound r k a) P F =
        com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n a (fun o => IsSaturated_1.fg_adjoin_and_is_transcendence_basis r k m (fun l => F o ((), l))) := by
    intro F hF
    have hF' : siegel_uniformization_1 (fun o (i : Fin (r + 1)) => F o ((), i)) := siegel_uniformization_comp_equiv hF log_104
    have ht := IsSaturated_1.theta_signed_value_reindex_2 (w.sys P h7) h_loc_13194 uniform_intermediate_valuation_condition_1 ha hF' 0
    simp only [theta_signed_value, Int.cast_zero, power_series_lift_zero_1] at ht
    rw [residue_field_value, dif_pos h7]
    exact ht
  have e1 : residue_field_value (w := w) n (IsSaturated_1.finite_relation_data_of_height_bound r k a) P (fun ω => E ω + E' ω) =
      com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n a (fun o => IsSaturated_1.fg_adjoin_and_is_transcendence_basis r k m (fun l => E o ((), l)) +
        IsSaturated_1.fg_adjoin_and_is_transcendence_basis r k m (fun l => E' o ((), l))) := by
    rw [key _ hsum]
    congr 1
    funext o
    exact map_add (coefficient_add_hom r k m (ZMod ((P : ℕ) ^ n))) (E o) (E' o)
  rw [e1, key _ hE]
  have h_loc_7251 : siegel_uniformization_1 (exi_114 (fun o => IsSaturated_1.fg_adjoin_and_is_transcendence_basis r k m (fun l => E o ((), l)))
      (fun o => IsSaturated_1.fg_adjoin_and_is_transcendence_basis r k m (fun l => E' o ((), l)))) := by
    have hs := surjective_of_degree_lt_prime hP n uniform_intermediate_valuation_condition_1 h_loc_13194
    have := siegel_uniformization_1.comp h_loc_17983 (prime_condition_of_surjective ((coefficient_add_hom r k m (ZMod ((P : ℕ) ^ n))).prodMap
      (coefficient_add_hom r k m (ZMod ((P : ℕ) ^ n)))) (by rw [AddMonoidHom.coe_prodMap]; exact hs.prodMap hs))
    exact this
  exact h _ _ h_loc_7251

end ExtendedRiemannHypothesis_1.Full_1.PrimeMatrixReduction
