module

public import P.ExistsRingModelOfProductIndependence_M40072
import P.WeightedSumOnCountFibre_M13762

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteProductBounds
open FiniteConfigurations_2
variable {V : Type} [Fintype V] [DecidableEq V] (φ : BoundedTensorFunctional V)

section h_arg_2848
variable {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

theorem weighted_tensor_size_mono_1 {S T : (∀ v, X v) → ℚ} (d : ∀ v, X v → ℕ) (e : ℕ) (hT : ∀ x, T x ≠ 0 → e ≤ ∑ v, d v (x v))
    (hS : ∀ x, S x = if ∑ v, d v (x v) = e then T x else 0) (h0 : S ≠ 0) (wt : ∀ v, X v → ℝ) :
    φ.weighted_tensor_size S wt ≤ φ.weighted_tensor_size T wt := by
  classical
  refine φ.bilinear_transfer_weight_bound (A := fun v a b => if a = b then Polynomial.X ^ d v a else 0) (e := e)
    (exists_factor_weighted_sum.2 fun x => ?_) h0 fun x z _ h => ?_
  · have h_loc_2541 : weighted_polynomial_sum (fun v a b => if a = b then Polynomial.X ^ d v a else 0) T x =
        Polynomial.X ^ (∑ v, d v (x v)) * Polynomial.C (T x) := by
      rw [weighted_polynomial_sum, sum_eq_single x (fun z _ hz => ?_) (by simp)]
      · simp [prod_pow_eq_pow_sum]
      · obtain ⟨v, wed_100⟩ := Function.ne_iff.1 hz
        rw [prod_eq_zero (mem_univ v) (by simp [wed_100.symm]), zero_mul]
    rw [h_loc_2541, hS]
    rcases eq_or_ne (T x) 0 with hx | hx
    · exact ⟨0, by simp [hx], by simp [hx]⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hT x hx)
    refine ⟨Polynomial.X ^ k * Polynomial.C (T x), by rw [hk, pow_add, mul_assoc], ?_⟩
    rcases k with _ | k <;> simp [hk]
  · rw [show x = z from funext fun v => (ite_ne_right_iff.1 (h v)).1]

theorem weighted_fiber_support_transfer {Λ : V → Type} [∀ v, Fintype (Λ v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (c : ∀ v, X v → Λ v) (c' : ∀ v, Y v → Λ v) (β β' : ∀ v, Λ v → ℝ) (h0 : S ≠ 0)
    (h : ∀ n τ, weighted_sum_on_count_fibre c S n τ ≠ 0 → weighted_sum_on_count_fibre c' T n τ ≠ 0 ∧
      φ.val (weighted_sum_on_count_fibre c S n τ) + weighted_degree_sum β τ ≤ φ.val (weighted_sum_on_count_fibre c' T n τ) + weighted_degree_sum β' τ) :
    (φ.weighted_tensor_size S fun v a => β v (c v a)) ≤ φ.weighted_tensor_size T fun v a => β' v (c' v a) := by
  refine le_of_log_error_1 (C := φ.G * ∑ v, (Fintype.card (Λ v) : ℝ)) (n := 1) fun m _ => ?_
  obtain ⟨τ, hτ, htop⟩ := φ.exists_nonzero_weighted_fiber c β h0 m
  rw [mul_one, mul_assoc]
  linarith [(h m τ hτ).2, φ.weighted_degree_sum_le c' β' T m τ (h m τ hτ).1]

theorem valuation_pow_smul {a : ℚ} (ha : a ≠ 0) (h : ∀ T : (∀ v, X v) → ℚ, T ≠ 0 → φ.val (a • T) = φ.val T - 1)
    {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (k : ℕ) : φ.val (a ^ k • T) = φ.val T - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, h _ (smul_ne_zero (pow_ne_zero k ha) h0), ih, Nat.cast_succ, sub_sub]

end h_arg_2848

section h_arg_4302
variable {N N' : RootedDirectionSystem V} (o : V)

theorem valuation_add_const (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) (c : ℝ) :
    N.val φ o (fun a => w a + c) = N.val φ o w + c :=
  le_antisymm (RootedDirectionSystem.val_le_add_of_weight_le φ o h0 fun _ => le_rfl)
    (le_sub_iff_add_le.1 ((RootedDirectionSystem.val_le_add_of_weight_le φ o h0 (c := -c) fun _ => by simp).trans_eq (sub_eq_add_neg _ _).symm))

section unit
variable {o} {M : Type} [Fintype M] {S : Finset V} (ho : o ∈ S) (m₀ : M)

omit [Fintype V] [Fintype M] in
include ho in
theorem augmented_coordinates_injective (N : RootedDirectionSystem V) :
    Function.Injective fun (p : N.U × M) (v : V) => (N.l p.1 v, if v ∈ S then p.2 else m₀) := fun p q h =>
  Prod.ext (N.inj (funext fun v => congrArg Prod.fst (congrFun h v)))
    (by simpa [ho] using congrArg Prod.snd (congrFun h o))

def transform_direction_system (N : RootedDirectionSystem V) : RootedDirectionSystem V where
  U := N.U × M
  X := N.X × M
  c p := N.c p.1
  l p v := (N.l p.1 v, if v ∈ S then p.2 else m₀)
  inj := augmented_coordinates_injective ho m₀ N

theorem value_reindex_eq_add_log_card (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) : (transform_direction_system ho m₀ N).val φ o (fun a => w a.1) =
    N.val φ o w + φ.g S * Real.log (Fintype.card M) := by
  classical
  refine Eq.trans ?_ ((RootedDirectionSystem.value_eq_log_card_correction (b := fun _ => true) φ ho m₀ (fun _ _ => rfl) h0 w).trans
    (valuation_add_const φ o h0 w _))
  exact RootedDirectionSystem.transfer_of_surjective_reindexing (N := N.cat (fun _ => true) ho m₀) (N' := transform_direction_system ho m₀ N) φ o (fun p => ⟨p, .inl rfl⟩)
    (fun p => ⟨p.1, rfl⟩) (fun _ => rfl) (fun _ _ _ => Iff.rfl) (h0.elim fun u hu => ⟨(u, m₀), hu⟩) fun _ => rfl

end unit

open Classical in
theorem valuation_comparison_of_linear_combination (A : V → N'.X → N.X → ℤ) (k : N'.U → N.U → ℤ)
    (hA : ∀ u x, ∏ v, A v (x v) (N.l u v) = ∑ u', if x = N'.l u' then k u' u else 0)
    (hc : ∀ u', N'.c u' = ∑ u, k u' u * N.c u) (h0 : ∃ u, N'.c u ≠ 0) {w' : N'.X → ℝ} {w : N.X → ℝ}
    (hw : ∀ u' u, k u' u ≠ 0 → w' (N'.l u' o) ≤ w (N.l u o)) : N'.val φ o w' ≤ N.val φ o w := by
  refine φ.exists_dependent_tuple A (fun x => ?_) (RootedDirectionSystem.model_ne_zero_of_coeff_ne_zero h0) fun x z hz hx => ?_
  · have h1 : map_sum_bilinear_columns (fun v a b => (A v a b : ℚ)) N.exists_ring_model_of_product_independence x = ∑ u, (∏ v, (A v (x v) (N.l u v) : ℚ)) * N.c u := by
      simp only [map_sum_bilinear_columns, RootedDirectionSystem.exists_ring_model_of_product_independence, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ite_true]
    simp only [h1, ← Int.cast_prod, hA, Int.cast_sum, Int.cast_ite, Int.cast_zero, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u' _ => ?_
    split_ifs <;> simp [hc]
  · obtain ⟨u, rfl⟩ := RootedDirectionSystem.exists_preimage_of_nonzero hz
    obtain ⟨u', -, hu'⟩ := exists_ne_zero_of_sum_ne_zero (hA u x ▸ prod_ne_zero_iff.2 fun v _ => hx v)
    obtain ⟨rfl, hk⟩ := ite_ne_right_iff.1 hu'
    simpa using hw u' u hk

end h_arg_4302
end Ari_102.FiniteConfigurations.FiniteProductBounds
