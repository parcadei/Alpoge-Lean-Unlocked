module

public import P.UniformizationRowSum_M01645
public import P.ExistsUnitInColumn_M12765
public import P.PrimePowerLiftConditionReindex_M74183
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

def block_matrix_action {R κ Δ τ : Type} [CommRing R] [Fintype Δ] (e : κ × Δ → τ) (g : Matrix Δ Δ R) (X : τ → R) :
    τ → R := by
  classical
  exact fun t => if h : ∃ x, e x = t then ∑ d, g h.choose.2 d * X (e (h.choose.1, d)) else X t

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

namespace ModularMatrices

theorem block_matrix_action_apply {R κ Δ τ : Type} [CommRing R] [Fintype Δ] {e : κ × Δ → τ} (he : Function.Injective e)
    (g : Matrix Δ Δ R) (X : τ → R) (k : κ) (d : Δ) :
    block_matrix_action e g X (e (k, d)) = ∑ d', g d d' * X (e (k, d')) := by
  have h : ∃ x, e x = e (k, d) := ⟨(k, d), rfl⟩
  have hc : h.choose = (k, d) := he h.choose_spec
  simp only [block_matrix_action]
  rw [dif_pos h, hc]

theorem block_matrix_action_outside_range {R κ Δ τ : Type} [CommRing R] [Fintype Δ] (e : κ × Δ → τ) (g : Matrix Δ Δ R)
    (X : τ → R) {t : τ} (ht : ¬∃ x, e x = t) : block_matrix_action e g X t = X t := by
  simp only [block_matrix_action]
  rw [dif_neg ht]

theorem block_matrix_action_mul {R κ Δ τ : Type} [CommRing R] [Fintype Δ] {e : κ × Δ → τ} (he : Function.Injective e)
    (g h : Matrix Δ Δ R) (X : τ → R) : block_matrix_action e (g * h) X = block_matrix_action e g (block_matrix_action e h X) := by
  funext t
  by_cases ht : ∃ x, e x = t
  · obtain ⟨⟨k, d⟩, rfl⟩ := ht
    simp only [block_matrix_action_apply he, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · rw [block_matrix_action_outside_range e _ _ ht, block_matrix_action_outside_range e _ _ ht, block_matrix_action_outside_range e _ _ ht]

theorem block_matrix_one {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (X : τ → R) : block_matrix_action e (1 : Matrix Δ Δ R) X = X := by
  funext t
  by_cases ht : ∃ x, e x = t
  · obtain ⟨⟨k, d⟩, rfl⟩ := ht
    rw [block_matrix_action_apply he]
    simp [Matrix.one_apply]
  · exact block_matrix_action_outside_range e _ _ ht

theorem block_matrix_action_transvection {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (α γ : Δ) (c : R) (X : τ → R) (k : κ) (d : Δ) :
    block_matrix_action e (Matrix.transvection α γ c) X (e (k, d)) =
      if d = α then X (e (k, α)) + c * X (e (k, γ)) else X (e (k, d)) := by
  rw [block_matrix_action_apply he]
  split_ifs with hd
  · rw [hd]
    have h := Matrix.transvection_mul_apply_same (i := α) (j := γ) () c (Matrix.of fun d' (_ : Unit) => X (e (k, d')))
    simpa only [Matrix.mul_apply, Matrix.of_apply] using h
  · have h := Matrix.transvection_mul_apply_of_ne (i := α) (j := γ) d () hd c (Matrix.of fun d' (_ : Unit) => X (e (k, d')))
    simpa only [Matrix.mul_apply, Matrix.of_apply] using h

def matrix_action_equiv {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (g h : Matrix Δ Δ R) (hgh : g * h = 1) (h_loc_23285 : h * g = 1) :
    (τ → R) ≃ (τ → R) where
  toFun := block_matrix_action e g
  invFun := block_matrix_action e h
  left_inv X := by
    show block_matrix_action e h (block_matrix_action e g X) = X
    rw [← block_matrix_action_mul he, h_loc_23285, block_matrix_one he]
  right_inv X := by
    show block_matrix_action e g (block_matrix_action e h X) = X
    rw [← block_matrix_action_mul he, hgh, block_matrix_one he]

def coordinate_triple_equiv {R τ : Type} [CommRing R] [DecidableEq τ] {a b : τ} (hab : a ≠ b) (c : R) :
    (τ → R) ≃ (τ → R) where
  toFun x := Function.update x a (x a + c * x b)
  invFun x := Function.update x a (x a - c * x b)
  left_inv x := by
    funext j
    rcases eq_or_ne j a with rfl | hj
    · simp [Function.update_of_ne hab.symm]
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    rcases eq_or_ne j a with rfl | hj
    · simp [Function.update_of_ne hab.symm]
    · simp [Function.update_of_ne hj]

theorem matrix_action_uniformization {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ] [DecidableEq τ]
    {e : κ × Δ → τ} (he : Function.Injective e) {g h : Matrix Δ Δ (ZMod (p ^ n))} (hgh : g * h = 1)
    (h_loc_23285 : h * g = 1) {G : characteristic_locus → τ → ZMod (p ^ n)} (hG : siegel_uniformization_1 G) : siegel_uniformization_1 fun ω => block_matrix_action e g (G ω) := by
  have h' : siegel_uniformization_1 fun ω => matrix_action_equiv he g h hgh h_loc_23285 (G ω) := hG.comp (uniform_fibers_of_equiv _)
  exact h'

theorem theta_diagonal_estimate (S : DerivationEmbeddingInvariance D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ]
    [DecidableEq τ] {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ t, com_125.nonnegative_function_family_bound n (A t)) (d : Δ → (ZMod (p ^ n))ˣ) {F : characteristic_locus → τ → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S n A (fun ω => block_matrix_action e (Matrix.diagonal fun i => (d i : ZMod (p ^ n))) (F ω)) =
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n A F := by
  have hu : ∀ t, ∃ u : (ZMod (p ^ n))ˣ, ∀ X : τ → ZMod (p ^ n),
      block_matrix_action e (Matrix.diagonal fun i => (d i : ZMod (p ^ n))) X t = u * X t := by
    intro t
    by_cases ht : ∃ x, e x = t
    · obtain ⟨⟨k, j⟩, rfl⟩ := ht
      refine ⟨d j, fun X => ?_⟩
      rw [block_matrix_action_apply he]
      simp [Matrix.diagonal_apply]
    · exact ⟨1, fun X => by rw [block_matrix_action_outside_range e _ _ ht]; simp⟩
  choose u hu using hu
  simp only [com_125.Cone.homogeneous_mem_span_of_degree_gt, hu]
  exact finset_sum_character_congr_1 fun t _ =>
    com_125.Cone.filtration_increments_scale_invariant S (hA t) (u t) (((joint_iff_marginals_and_independence (E := fun α ω => F ω α)).1 hF).1 t)

theorem theta_coordinate_comparison (S : DerivationEmbeddingInvariance D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ]
    [DecidableEq τ] {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ t, com_125.nonnegative_function_family_bound n (A t)) (h_loc_4851 : ∀ k d d', A (e (k, d)) = A (e (k, d'))) {α γ : Δ} (hαγ : α ≠ γ)
    (c : ZMod (p ^ n)) {F : characteristic_locus → τ → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) :
    siegel_uniformization_1 (fun ω => block_matrix_action e (Matrix.transvection α γ c) (F ω)) ∧
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n A (fun ω => block_matrix_action e (Matrix.transvection α γ c) (F ω)) = com_125.Cone.homogeneous_mem_span_of_degree_gt S n A F := by
  set T := Matrix.transvection α γ c with hT
  suffices key : ∀ s : Finset τ, siegel_uniformization_1 (fun ω t => if t ∈ s then block_matrix_action e T (F ω) t else F ω t) ∧
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n A (fun ω t => if t ∈ s then block_matrix_action e T (F ω) t else F ω t) = com_125.Cone.homogeneous_mem_span_of_degree_gt S n A F by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using hF, by simp⟩
  | @insert t0 s exc_101 ih =>
    obtain ⟨hU, hM⟩ := ih
    set integral_matrix_candidates : characteristic_locus → τ → ZMod (p ^ n) := fun ω t => if t ∈ s then block_matrix_action e T (F ω) t else F ω t with h_le_7113
    by_cases hk : ∃ k, e (k, α) = t0
    · obtain ⟨k, rfl⟩ := hk
      have hα : ∀ ω, block_matrix_action e T (F ω) (e (k, α)) = F ω (e (k, α)) + c * F ω (e (k, γ)) := fun ω => by
        rw [hT, block_matrix_action_transvection he, if_pos rfl]
      have hγ : ∀ ω, block_matrix_action e T (F ω) (e (k, γ)) = F ω (e (k, γ)) := fun ω => by
        rw [hT, block_matrix_action_transvection he, if_neg hαγ.symm]
      have eva_108 : e (k, α) ≠ e (k, γ) := fun h => hαγ (congrArg Prod.snd (he h))
      have int_109 : (fun ω t => if t ∈ insert (e (k, α)) s then block_matrix_action e T (F ω) t else F ω t) =
          fun ω => Function.update (integral_matrix_candidates ω) (e (k, α)) (integral_matrix_candidates ω (e (k, α)) + c * integral_matrix_candidates ω (e (k, γ))) := by
        funext ω t
        by_cases h_loc_16547 : t = e (k, α)
        · subst h_loc_16547
          simp [h_le_7113, exc_101, hα, hγ]
        · simp [h_le_7113, Function.update_of_ne h_loc_16547, Finset.mem_insert, h_loc_16547]
      have hst : ∀ m, ∀ μ ∈ ima_100 p, A (e (k, α)) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (e (k, γ)) m μ := by
        intro m μ _
        rw [h_loc_4851 k α γ]
        simp
      have h_loc_20222 := com_125.Cone.witness_update_of_weight_le S hA eva_108 0 hst 1 c hU
      simp only [Fin.val_zero, pow_zero, one_mul, Units.val_one] at h_loc_20222
      have hU' : siegel_uniformization_1 fun ω => coordinate_triple_equiv eva_108 c (integral_matrix_candidates ω) := hU.comp (uniform_fibers_of_equiv _)
      rw [int_109]
      exact ⟨hU', h_loc_20222.trans hM⟩
    · have int_109 : (fun ω t => if t ∈ insert t0 s then block_matrix_action e T (F ω) t else F ω t) = integral_matrix_candidates := by
        funext ω t
        by_cases h_loc_16547 : t = t0
        · subst h_loc_16547
          have hfix : block_matrix_action e T (F ω) t = F ω t := by
            by_cases hx : ∃ x, e x = t
            · obtain ⟨⟨k, d⟩, rfl⟩ := hx
              have hd : d ≠ α := fun hd => hk ⟨k, by rw [hd]⟩
              rw [hT, block_matrix_action_transvection he, if_neg hd]
            · exact block_matrix_action_outside_range e _ _ hx
          simp [h_le_7113, exc_101, hfix]
        · simp [h_le_7113, Finset.mem_insert, h_loc_16547]
      rw [int_109]
      exact ⟨hU, hM⟩

end ModularMatrices

theorem nonnegative_family_bound (S : DerivationEmbeddingInvariance D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ] [DecidableEq τ]
    {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0} (hA : ∀ t, com_125.nonnegative_function_family_bound n (A t))
    (h_loc_4851 : ∀ k d d', A (e (k, d)) = A (e (k, d'))) (g : (Matrix Δ Δ (ZMod (p ^ n)))ˣ)
    {F : characteristic_locus → τ → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S n A (fun ω => block_matrix_action e (g : Matrix Δ Δ (ZMod (p ^ n))) (F ω)) = com_125.Cone.homogeneous_mem_span_of_degree_gt S n A F := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    congr 1
    funext ω
    exact Subsingleton.elim _ _
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt⟩
  haveI : IsLocalRing (ZMod (p ^ n)) :=
    IsLocalRing.of_surjective (PadicInt.toZModPow (p := p) n) (ZMod.ringHom_surjective _)
  have key := ModularMatrices.matrix_induction_of_transvections (R := ZMod (p ^ n)) (Δ := Δ)
    (fun g => ∀ G : characteristic_locus → τ → ZMod (p ^ n), siegel_uniformization_1 G →
      siegel_uniformization_1 (fun ω => block_matrix_action e g (G ω)) ∧ com_125.Cone.homogeneous_mem_span_of_degree_gt S n A (fun ω => block_matrix_action e g (G ω)) = com_125.Cone.homogeneous_mem_span_of_degree_gt S n A G)
    (fun d G hG => ⟨ModularMatrices.matrix_action_uniformization he (h := Matrix.diagonal fun i => ((d i)⁻¹ : (ZMod (p ^ n))ˣ))
        (by simp [Matrix.diagonal_mul_diagonal]) (by simp [Matrix.diagonal_mul_diagonal]) hG,
      ModularMatrices.theta_diagonal_estimate S he hA d hG⟩)
    (fun g α γ c hαγ ih G hG => by
      obtain ⟨h1, h2⟩ := ih G hG
      obtain ⟨h3, h4⟩ := ModularMatrices.theta_coordinate_comparison S he hA h_loc_4851 hαγ c h1
      simp only [ModularMatrices.block_matrix_action_mul he]
      exact ⟨h3, h4.trans h2⟩) g
  exact (key F hF).2

theorem uniformization_matrix_action (S : DerivationEmbeddingInvariance D) {n : ℕ} {κ Δ : Type} [Fintype κ] [DecidableEq κ] [Fintype Δ] [DecidableEq Δ]
    {b : κ → ℕ → ℝ → ℝ≥0} (hb : ∀ k, com_125.nonnegative_function_family_bound n (b k)) (g : (Matrix Δ Δ (ZMod (p ^ n)))ˣ)
    {F : characteristic_locus → κ × Δ → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun x : κ × Δ => b x.1) (fun ω (x : κ × Δ) => ∑ d, (g : Matrix Δ Δ (ZMod (p ^ n))) x.2 d * F ω (x.1, d)) =
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun x : κ × Δ => b x.1) F := by
  have h := nonnegative_family_bound S (e := (id : κ × Δ → κ × Δ)) Function.injective_id (A := fun x : κ × Δ => b x.1)
    (fun x => hb x.1) (fun _ _ _ => rfl) g hF
  have hg : ∀ X : κ × Δ → ZMod (p ^ n), block_matrix_action (id : κ × Δ → κ × Δ) (g : Matrix Δ Δ (ZMod (p ^ n))) X =
      fun x => ∑ d, (g : Matrix Δ Δ (ZMod (p ^ n))) x.2 d * X (x.1, d) := by
    intro X
    funext x
    simpa using ModularMatrices.block_matrix_action_apply (e := (id : κ × Δ → κ × Δ)) Function.injective_id
      (g : Matrix Δ Δ (ZMod (p ^ n))) X x.1 x.2
  simpa only [hg] using h

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
