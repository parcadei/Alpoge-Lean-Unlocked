module

public import P.UniformPrimeResidueBound_M38783
public import P.FlatUltrafilterModel_M04735
public import P.LocalComponentLifting_M51577
public import P.ExistsRelationWithNonzeroConstant_M12603
public import P.SignOrderSmulOfBounds_M65160
public import P.MapFinsetSum_M10057
public import P.PrimeIdealExtensionStep_M48617

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

open Classical in
theorem siegel_prime_power_estimate (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} (hn : 1 ≤ n)
    (hrp : r < (P : ℕ)) {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : characteristic_locus → 𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)}
    (int_109 : siegel_uniformization_1 Z) {a : ℝ≥0} (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, com_125.nonnegative_function_family_bound n (b β))
    (hc : ∀ β, com_125.nonnegative_function_family_bound n (c β)) (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ ima_100 (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F)
    (hz : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) =
      w.homogeneous_mem_span_of_degree_gt P n (fun x : 𝔅 × Fin (r + 1) => (a • sign_order_of_bounds r (b x.1) (c x.1)) x.2)
        fun x ω => exists_unique_power_series_lift (((v.val + 1 : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2) (s : ℤ) :
    finite_point_modification (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) z
        (((s : prime_field_alg_closure P)) : OnePoint (prime_field_alg_closure P)) =
      w.homogeneous_mem_span_of_degree_gt P n (fun x : 𝔅 × Fin (r + 1) => ((3 * a) • sign_order_of_profiles r a (b x.1) (c x.1)) x.2)
        fun x ω => exists_unique_power_series_lift ((s : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2 := by
  haveI := (w.core P).dense
  set S := w.sys P h7 with hS
  set cc : Fin 3 → ℤ := fun v => ((v.val + 1 : ℕ) : ℤ) with hcc
  have h_loc_4302 : 3 < (P : ℕ) := by omega
  have com_102 : ∀ v : Fin 3, ((cc v : ℤ) : ZMod (P : ℕ)).val = v.val + 1 := fun v => by
    simp only [hcc, Int.cast_natCast]
    exact ZMod.val_natCast_of_lt (by omega)
  have h_loc_21733 : Function.Injective fun v => ((cc v : ℤ) : ZMod (P : ℕ)) := fun i j h => by
    have := congrArg ZMod.val h
    simp only [com_102] at this
    exact Fin.ext (by omega)
  have h_le_8713 : Function.Injective fun v => ((cc v : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := fun i j h => by
    apply h_loc_21733
    apply (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))).injective
    simpa [map_intCast] using h
  set X : ℤ → (w.core P).W'.M.F := fun t =>
    prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n (a • sign_order_of_bounds r (b β) (c β)) (fun ω => Z ω β) t with hX
  have h_loc_16777 : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = (w.core P).exi_102 (X (cc v)) := by
    intro v
    rw [hz v]
    exact PrimeModulus_1.uniform_sign_order_family w P h7 int_109 _ (fun β => PrimeModulus_1.sign_order_smul_of_bounds a (hb β) (hc β)) (cc v)
  have h1 : finite_point_modification (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
      z (((s : prime_field_alg_closure P)) : OnePoint (prime_field_alg_closure P)) = Ari_102.PrimeLocalAnalysis.int_109 (P : ℕ) cc (fun v => (w.core P).exi_102 (X (cc v))) s := by
    unfold Ari_102.PrimeLocalAnalysis.int_109
    apply finite_point_modification_congr
    intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    have hex : ∃ i', ((cc i' : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = ((((i.val + 1 : ℕ) : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) :=
      ⟨i, rfl⟩
    rw [dif_pos hex, h_loc_16777 i]
    have hi : hex.choose = i := h_le_8713 (OnePoint.coe_injective hex.choose_spec)
    rw [hi]
  have h2 := com_125.map_interpolate_filtration_at_int (w.core P) cc h_le_8713 (fun v => X (cc v)) s
  have h_loc_15324 : Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.filtration_data_of_injective_cast (P : ℕ) cc = {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} := by
    ext u
    simp only [Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.filtration_data_of_injective_cast, Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.prime_ideal_extension_step, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero, hcc]
    norm_num
    tauto
  have h3 : Ari_102.PrimeLocalAnalysis.int_109 (P : ℕ) cc (fun v => X (cc v)) s =
      real_place_factor (P : ℕ) {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} (fun v => X (projective_residue_lift v))
        (OnePoint.some (s : ZMod (P : ℕ))) := by
    rw [Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.periodic_family_of_injective_residues (w := fun v => X (projective_residue_lift v)) (fun i => ?_) s, h_loc_15324]
    all_goals first
      | rfl
      | (show X (projective_residue_lift (((cc i : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = X (cc i)
         congr 1
         change (((cc i : ℤ) : ZMod (P : ℕ)).val : ℤ) = cc i
         rw [com_102 i])
  have h4 := uniform_prime_residue_bound S w.exists_int_of_linear_tests hn h_loc_4302 hrp int_109 ha b c hb hc hb01 hbs hcb s
  rw [h1, ← h2, h3, h4]
  exact (PrimeModulus_1.uniform_sign_order_family w P h7 int_109 _
    (fun β => PrimeModulus_1.sign_order_of_binary_support ha (hb β) (hc β) (hb01 β) fun j μ h => ⟨(hbs β j μ h).2.1, (hbs β j μ h).2.2⟩) s).symm

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
