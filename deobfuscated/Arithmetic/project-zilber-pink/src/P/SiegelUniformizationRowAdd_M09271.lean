module

public import P.ProjectiveWeightedValue_M69870
public import P.UniformizationRowSum_M01645
public import P.PolynomialExpressionBoundMapOfMonomial_M47207

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels Ari_102.Pri_101 MetricCone weighted_atlas_transform com_125.Cone

section h_arg_13895
variable {σ Γ : Type} [Fintype σ] [DecidableEq σ]

theorem entropy_le_of_sparse_coordinates (F : characteristic_locus → σ → Γ) (hF : ∀ α, Loc fun ω => F ω α) : H F ≤ ∑ α, H fun ω => F ω α := by
  have key : ∀ s : Finset σ, H (fun ω (x : s) => F ω x) ≤ ∑ α ∈ s, H fun ω => F ω α := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hc : Loc fun _ : characteristic_locus => () := ⟨∅, fun _ _ _ => rfl⟩
      have h0 := entropy_le_bin_entropy_add_mul_log hc ()
      have hpr : thi_100 (fun _ : characteristic_locus => () ≠ ()) = 0 := by simp [thi_100]
      rw [hpr] at h0
      simp only [Real.binEntropy_zero, zero_mul, add_zero] at h0
      have h1 : H (fun ω (x : (∅ : Finset σ)) => F ω x) ≤ H fun _ : characteristic_locus => () :=
        entropy_le_of_observable hc fun ω ω' _ => funext fun x => absurd x.2 (Finset.notMem_empty _)
      simpa using h1.trans h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hs : Loc fun ω (x : s) => F ω x := Loc.wei_100 (Z := fun (x : s) ω => F ω x) fun x => hF x
      have h_loc_24996 : observable_relation (fun ω (x : (insert a s : Finset σ)) => F ω x)
          (exi_114 (fun ω => F ω a) fun ω (x : s) => F ω x) := by
        intro ω ω' h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
        funext ⟨x, hx⟩
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact h1
        · exact congrFun h2 ⟨x, hx'⟩
      calc H (fun ω (x : (insert a s : Finset σ)) => F ω x)
          ≤ H (exi_114 (fun ω => F ω a) fun ω (x : s) => F ω x) := entropy_le_of_observable ((hF a).exi_114 hs) h_loc_24996
        _ ≤ H (fun ω => F ω a) + H (fun ω (x : s) => F ω x) := joint_entropy_le_add (hF a) hs
        _ ≤ _ := by linarith
  calc H F ≤ H (fun ω (x : (Finset.univ : Finset σ)) => F ω x) :=
        entropy_le_of_observable (Loc.wei_100 (Z := fun (x : (Finset.univ : Finset σ)) ω => F ω x) fun x => hF x)
          fun ω ω' h => funext fun α => congrFun h ⟨α, Finset.mem_univ α⟩
    _ ≤ _ := key _

theorem siegel_uniformization_row_add {m : ℕ} [NeZero m] {i j : σ} (hij : i ≠ j) {E : σ → characteristic_locus → ZMod m}
    (hE : siegel_uniformization_1 fun ω α => E α ω) (s : ZMod m) : siegel_uniformization_1 fun ω α => row_transvection E i j s α ω := by
  let e : (σ → ZMod m) ≃ (σ → ZMod m) :=
    { toFun := fun x => Function.update x i (x i + s * x j)
      invFun := fun x => Function.update x i (x i - s * x j)
      left_inv := fun x => by
        funext α
        by_cases h : α = i
        · subst h; simp [Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne h]
      right_inv := fun x => by
        funext α
        by_cases h : α = i
        · subst h; simp [Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne h] }
  have h := siegel_uniformization_comp_equiv hE e
  convert h using 1
  funext ω α
  by_cases h : α = i
  · subst h; simp [e, row_transvection, Function.update_of_ne hij.symm]
  · simp [e, row_transvection, Function.update_of_ne h]

end h_arg_13895

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D)
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem uniform_residue_family_estimate {n : ℕ} (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, nonnegative_function_family_bound n (b α)) {ϱ : ℝ≥0}
    (h_loc_1054 : ∀ α, ∀ μ ∈ ima_100 p, b α 0 μ ≤ ϱ) {i j : σ} (hij : i ≠ j) {E E'' : σ → characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 fun ω α => E α ω) (h_loc_129 : siegel_uniformization_1 fun ω α => E'' α ω) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (h : ∀ (s : ZMod (p ^ n)) α, thi_100 (fun ω => row_transvection E i j s α ω ≠ row_transvection E'' i j s α ω) ≤ ε)
    (s : ℤ) :
    dist (residue_pair_measure_1 S n b E i j s) (residue_pair_measure_1 S n b E'' i j s) ≤
      4 * ϱ * (√(Fintype.card σ) * exists_uniform_approximation_exponent ε (n * Real.log p)) := by
  have h₁ := siegel_uniformization_row_add hij hE (s : ZMod (p ^ n))
  have h₂ := siegel_uniformization_row_add hij h_loc_129 (s : ZMod (p ^ n))
  refine (dist_homogeneous_span_le_entropy S hb h_loc_1054 h₁ h₂).trans ?_
  gcongr
  rw [exists_uniform_approximation_exponent, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  have hloc : ∀ α, Loc fun ω => row_transvection E i j (s : ZMod (p ^ n)) α ω -
      row_transvection E'' i j (s : ZMod (p ^ n)) α ω := fun α =>
    (h₁.1.exi_114 h₂.1).comp fun x : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) => x.1 α - x.2 α
  refine (entropy_le_of_sparse_coordinates _ hloc).trans ?_
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) = n * Real.log p := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have exh_100 : 0 ≤ (n : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  calc ∑ α, H (fun ω => row_transvection E i j (s : ZMod (p ^ n)) α ω - row_transvection E'' i j (s : ZMod (p ^ n)) α ω)
      ≤ ∑ _α : σ, (Real.binEntropy ε + ε * (n * Real.log p)) := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine (entropy_le_bin_entropy_add_mul_log (hloc α) 0).trans ?_
        have hq : thi_100 (fun ω => row_transvection E i j (s : ZMod (p ^ n)) α ω -
            row_transvection E'' i j (s : ZMod (p ^ n)) α ω ≠ 0) ≤ ε := by
          simpa only [ne_eq, sub_eq_zero] using h (s : ZMod (p ^ n)) α
        have tan_101 : 0 ≤ thi_100 (fun ω => row_transvection E i j (s : ZMod (p ^ n)) α ω -
            row_transvection E'' i j (s : ZMod (p ^ n)) α ω ≠ 0) := by
          unfold thi_100; exact MeasureTheory.measureReal_nonneg
        rw [hcard]
        gcongr
        exact Real.binEntropy_strictMonoOn.monotoneOn ⟨tan_101, by linarith⟩ ⟨hε, by linarith⟩ hq
    _ = Fintype.card σ * (Real.binEntropy ε + ε * (n * Real.log p)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem real_place_factor_sq_sub_le {M : Fin_101.{0} (padic_matrix_set_transform p)} (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N z r) ^ 2 - isi_100 (real_place_factor p N z' r) ^ 2 ≤
      (∑ v ∈ N, dist (z v) (z' v)) * ∑ v ∈ N, (isi_100 (z v) + isi_100 (z' v)) := by
  have hd := ContinuousMeasureTheory_1.dist_place_factor_le_sum N r (z := z) (z' := z')
  have hn : ∀ y : OnePoint (ZMod p) → M.F, isi_100 (real_place_factor p N y r) ≤ ∑ v ∈ N, isi_100 (y v) := fun y => by
    have h := ContinuousMeasureTheory_1.dist_place_factor_le_sum N r (z := y) (z' := fun _ => 0)
    rw [ContinuousMeasureTheory_1.finite_point_modification_zero_1] at h
    exact h
  have ha := hn z
  have hb := hn z'
  have h0 : 0 ≤ isi_100 (real_place_factor p N z' r) := dist_nonneg
  have h_loc_23187 : 0 ≤ isi_100 (real_place_factor p N z r) := dist_nonneg
  have h_loc_16003 : isi_100 (real_place_factor p N z r) - isi_100 (real_place_factor p N z' r) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
    have := dist_triangle (real_place_factor p N z r) (real_place_factor p N z' r) 0
    unfold isi_100
    linarith
  rw [Finset.sum_add_distrib]
  have hD : 0 ≤ ∑ v ∈ N, dist (z v) (z' v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  nlinarith [mul_le_mul_of_nonneg_right h_loc_16003 (add_nonneg h_loc_23187 h0), mul_le_mul_of_nonneg_left (add_le_add ha hb) hD]

end com_125
