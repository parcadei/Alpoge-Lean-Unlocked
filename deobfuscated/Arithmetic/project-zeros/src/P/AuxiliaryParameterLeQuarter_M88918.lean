module
public import P.ExistsAevalCompatibleSpecialization_M56185
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace com_125.RealMeasure_1.ArithmeticHypotheses

theorem auxiliary_parameter_zero (γ e : ℝ) : exists_uniform_auxiliary_parameters γ e 0 = 0 := rfl

theorem auxiliary_parameters_succ (γ e : ℝ) (N : ℕ) : exists_uniform_auxiliary_parameters γ e (N + 1) = exists_aeval_compatible_specialization γ e (exists_uniform_auxiliary_parameters γ e N) :=
  Function.iterate_succ_apply' _ _ _

theorem weighted_sequence_zero (γ : ℝ) (om : ℕ → ℝ) : weighted_sequence_term γ om 0 = om 0 + max γ 0 := if_pos rfl

theorem weighted_sequence_succ (γ : ℝ) (om : ℕ → ℝ) (i : ℕ) : weighted_sequence_term γ om (i + 1) = om i := by
  simp [weighted_sequence_term]

theorem max_zero_le_add {a b g : ℝ} (hg : 0 ≤ g) (h : a ≤ b + g) : max a 0 ≤ max b 0 + g :=
  max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])

theorem pos_part_sub_le {x c : ℝ} (hc : 0 ≤ c) : max x 0 - c ≤ max (x - c) 0 := by
  have h1 := le_max_left (x - c) 0
  have h2 := le_max_right (x - c) 0
  have : max x 0 ≤ max (x - c) 0 + c := max_le (by linarith) (by linarith)
  linarith

theorem max_mul_zero {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) : max (γ * x) 0 = γ * max x 0 := by
  rw [mul_max_of_nonneg _ _ hγ, mul_zero]

theorem threshold_nonneg (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : 0 ≤ exists_aeval_compatible_specialization γ e om i := by
  have h1 := le_max_right ((weighted_sequence_term γ om i + om i) / 2 - e) 0
  have h2 := le_max_right ((om i + om (i + 1)) / 2 - e) 0
  simp only [exists_aeval_compatible_specialization, function_adjusted_bound, adjusted_scale_bound]
  linarith

theorem antitone_specialization {γ e : ℝ} {om : ℕ → ℝ} (h : Antitone om) : Antitone (exists_aeval_compatible_specialization γ e om) := by
  refine antitone_nat_of_succ_le fun i => ?_
  have hp : weighted_sequence_term γ om (i + 1) ≤ weighted_sequence_term γ om i := by
    rw [weighted_sequence_succ]
    cases i with
    | zero => rw [weighted_sequence_zero]; linarith [le_max_right γ 0]
    | succ k => rw [weighted_sequence_succ]; exact h (Nat.le_succ k)
  have h1 : om (i + 1) ≤ om i := h (Nat.le_succ i)
  have h2 : om (i + 1 + 1) ≤ om (i + 1) := h (Nat.le_succ (i + 1))
  have a1 : max ((weighted_sequence_term γ om (i + 1) + om (i + 1)) / 2 - e) 0 ≤ max ((weighted_sequence_term γ om i + om i) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  have a2 : max ((om (i + 1) + om (i + 1 + 1)) / 2 - e) 0 ≤ max ((om i + om (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  simp only [exists_aeval_compatible_specialization, function_adjusted_bound, adjusted_scale_bound]
  linarith

theorem weighted_term_mono {γ : ℝ} {om mem_domain_of_image_mem : ℕ → ℝ} (h : ∀ i, om i ≤ mem_domain_of_image_mem i) (i : ℕ) : weighted_sequence_term γ om i ≤ weighted_sequence_term γ mem_domain_of_image_mem i := by
  cases i with
  | zero => rw [weighted_sequence_zero, weighted_sequence_zero]; linarith [h 0]
  | succ k => rw [weighted_sequence_succ, weighted_sequence_succ]; exact h k

theorem specialization_mono {γ e : ℝ} {om mem_domain_of_image_mem : ℕ → ℝ} (h : ∀ i, om i ≤ mem_domain_of_image_mem i) (i : ℕ) :
    exists_aeval_compatible_specialization γ e om i ≤ exists_aeval_compatible_specialization γ e mem_domain_of_image_mem i := by
  have hp := weighted_term_mono (γ := γ) h i
  have a1 : max ((weighted_sequence_term γ om i + om i) / 2 - e) 0 ≤ max ((weighted_sequence_term γ mem_domain_of_image_mem i + mem_domain_of_image_mem i) / 2 - e) 0 :=
    max_le_max (by linarith [h i]) le_rfl
  have a2 : max ((om i + om (i + 1)) / 2 - e) 0 ≤ max ((mem_domain_of_image_mem i + mem_domain_of_image_mem (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith [h i, h (i + 1)]) le_rfl
  simp only [exists_aeval_compatible_specialization, function_adjusted_bound, adjusted_scale_bound]
  linarith

theorem specialization_antitone_error {γ e e' : ℝ} (he : e ≤ e') (om : ℕ → ℝ) (i : ℕ) : exists_aeval_compatible_specialization γ e' om i ≤ exists_aeval_compatible_specialization γ e om i := by
  have a1 : max ((weighted_sequence_term γ om i + om i) / 2 - e') 0 ≤ max ((weighted_sequence_term γ om i + om i) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  have a2 : max ((om i + om (i + 1)) / 2 - e') 0 ≤ max ((om i + om (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  simp only [exists_aeval_compatible_specialization, function_adjusted_bound, adjusted_scale_bound]
  linarith

theorem specialization_sub_error_le {γ e : ℝ} (he : 0 ≤ e) (om : ℕ → ℝ) (i : ℕ) : exists_aeval_compatible_specialization γ 0 om i - e ≤ exists_aeval_compatible_specialization γ e om i := by
  have a1 := pos_part_sub_le (x := (weighted_sequence_term γ om i + om i) / 2) he
  have a2 := pos_part_sub_le (x := (om i + om (i + 1)) / 2) he
  simp only [exists_aeval_compatible_specialization, function_adjusted_bound, adjusted_scale_bound, sub_zero]
  linarith

theorem specialization_sub_const_le {γ c : ℝ} (hc : 0 ≤ c) (om : ℕ → ℝ) (i : ℕ) :
    exists_aeval_compatible_specialization γ 0 om i - c ≤ exists_aeval_compatible_specialization γ 0 (fun k => om k - c) i := by
  have hp : weighted_sequence_term γ (fun k => om k - c) i = weighted_sequence_term γ om i - c := by
    cases i with
    | zero => rw [weighted_sequence_zero, weighted_sequence_zero]; show om 0 - c + max γ 0 = om 0 + max γ 0 - c; ring
    | succ k => rw [weighted_sequence_succ, weighted_sequence_succ]
  have a1 := pos_part_sub_le (x := (weighted_sequence_term γ om i + om i) / 2) hc
  have a2 := pos_part_sub_le (x := (om i + om (i + 1)) / 2) hc
  rw [show (weighted_sequence_term γ om i + om i) / 2 - c = (weighted_sequence_term γ om i - c + (om i - c)) / 2 by ring] at a1
  rw [show (om i + om (i + 1)) / 2 - c = (om i - c + (om (i + 1) - c)) / 2 by ring] at a2
  simp only [exists_aeval_compatible_specialization, function_adjusted_bound, adjusted_scale_bound, sub_zero, hp]
  linarith

theorem specialization_scale {γ : ℝ} (hγ : 0 ≤ γ) (om : ℕ → ℝ) (i : ℕ) :
    exists_aeval_compatible_specialization γ 0 (fun k => γ * om k) i = γ * exists_aeval_compatible_specialization 1 0 om i := by
  have hp : weighted_sequence_term γ (fun k => γ * om k) i = γ * weighted_sequence_term 1 om i := by
    cases i with
    | zero =>
      rw [weighted_sequence_zero, weighted_sequence_zero, max_eq_left hγ, max_eq_left zero_le_one]
      show γ * om 0 + γ = γ * (om 0 + 1)
      ring
    | succ k => rw [weighted_sequence_succ, weighted_sequence_succ]
  simp only [exists_aeval_compatible_specialization, function_adjusted_bound, adjusted_scale_bound, sub_zero, hp]
  rw [show (γ * weighted_sequence_term 1 om i + γ * om i) / 2 = γ * ((weighted_sequence_term 1 om i + om i) / 2) by ring,
    show (γ * om i + γ * om (i + 1)) / 2 = γ * ((om i + om (i + 1)) / 2) by ring,
    max_mul_zero hγ, max_mul_zero hγ]
  ring

theorem auxiliary_parameter_nonneg (γ e : ℝ) (N i : ℕ) : 0 ≤ exists_uniform_auxiliary_parameters γ e N i := by
  cases N with
  | zero => simp [auxiliary_parameter_zero]
  | succ N => rw [auxiliary_parameters_succ]; exact threshold_nonneg _ _ _ _

theorem auxiliary_parameters_antitone {γ e : ℝ} (he : 0 ≤ e) (N : ℕ) : Antitone (exists_uniform_auxiliary_parameters γ e N) := by
  induction N with
  | zero => intro a b _; simp [auxiliary_parameter_zero]
  | succ N ih => rw [auxiliary_parameters_succ]; exact antitone_specialization ih

theorem auxiliary_parameter_le_succ_add_1 {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : exists_uniform_auxiliary_parameters γ e N i ≤ exists_uniform_auxiliary_parameters γ e N (i + 1) + max γ 0 := by
  have hg : 0 ≤ max γ 0 := le_max_right γ 0
  induction N generalizing i with
  | zero => simp only [auxiliary_parameter_zero, Pi.zero_apply, zero_add]; exact hg
  | succ N ih =>
    have hp : weighted_sequence_term γ (exists_uniform_auxiliary_parameters γ e N) i ≤ weighted_sequence_term γ (exists_uniform_auxiliary_parameters γ e N) (i + 1) + max γ 0 := by
      rw [weighted_sequence_succ]
      cases i with
      | zero => rw [weighted_sequence_zero]
      | succ k => rw [weighted_sequence_succ]; exact ih k
    have a1 := max_zero_le_add hg (show (weighted_sequence_term γ (exists_uniform_auxiliary_parameters γ e N) i + exists_uniform_auxiliary_parameters γ e N i) / 2 - e ≤
      (weighted_sequence_term γ (exists_uniform_auxiliary_parameters γ e N) (i + 1) + exists_uniform_auxiliary_parameters γ e N (i + 1)) / 2 - e + max γ 0 by linarith [ih i])
    have a2 := max_zero_le_add hg (show (exists_uniform_auxiliary_parameters γ e N i + exists_uniform_auxiliary_parameters γ e N (i + 1)) / 2 - e ≤
      (exists_uniform_auxiliary_parameters γ e N (i + 1) + exists_uniform_auxiliary_parameters γ e N (i + 1 + 1)) / 2 - e + max γ 0 by linarith [ih i, ih (i + 1)])
    rw [auxiliary_parameters_succ]
    simp only [exists_aeval_compatible_specialization, function_adjusted_bound, adjusted_scale_bound]
    linarith

theorem auxiliary_parameter_le_quarter_1 {γ e : ℝ} (hγ : γ ≤ 1) (he : 0 ≤ e) (N i : ℕ) : exists_uniform_auxiliary_parameters γ e N i ≤ N / 4 := by
  have h0 : ∀ N : ℕ, exists_uniform_auxiliary_parameters γ e N 0 ≤ N / 4 := by
    intro N
    induction N with
    | zero => simp [auxiliary_parameter_zero]
    | succ N ih =>
      have n0 := auxiliary_parameter_nonneg γ e N 0
      have n1 := auxiliary_parameter_nonneg γ e N 1
      have a1 : exists_uniform_auxiliary_parameters γ e N 1 ≤ exists_uniform_auxiliary_parameters γ e N 0 := auxiliary_parameters_antitone he N (Nat.zero_le 1)
      have hg : max γ 0 ≤ 1 := max_le hγ zero_le_one
      have hg0 : 0 ≤ max γ 0 := le_max_right γ 0
      have evr_100 : function_adjusted_bound γ e (exists_uniform_auxiliary_parameters γ e N) 0 ≤ (exists_uniform_auxiliary_parameters γ e N 0 + max γ 0 + exists_uniform_auxiliary_parameters γ e N 0) / 2 := by
        unfold function_adjusted_bound; rw [weighted_sequence_zero]; exact max_le (by linarith) (by linarith)
      have blm_100 : adjusted_scale_bound e (exists_uniform_auxiliary_parameters γ e N) 0 ≤ (exists_uniform_auxiliary_parameters γ e N 0 + exists_uniform_auxiliary_parameters γ e N 1) / 2 := by
        show max ((exists_uniform_auxiliary_parameters γ e N 0 + exists_uniform_auxiliary_parameters γ e N 1) / 2 - e) 0 ≤ _
        exact max_le (by linarith) (by linarith)
      have ht : exists_uniform_auxiliary_parameters γ e (N + 1) 0 = (function_adjusted_bound γ e (exists_uniform_auxiliary_parameters γ e N) 0 + adjusted_scale_bound e (exists_uniform_auxiliary_parameters γ e N) 0) / 2 := by
        rw [auxiliary_parameters_succ]; rfl
      rw [ht]
      push_cast
      linarith
  exact (auxiliary_parameters_antitone he N (Nat.zero_le i)).trans (h0 N)

theorem auxiliary_parameters_eq_zero_1 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : exists_uniform_auxiliary_parameters γ e N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [auxiliary_parameters_succ, ih]
    funext i
    have hg : max γ 0 = 0 := max_eq_right hγ
    have hp : weighted_sequence_term γ (0 : ℕ → ℝ) i = 0 := by
      cases i with
      | zero => rw [weighted_sequence_zero, hg]; simp
      | succ k => rw [weighted_sequence_succ]; rfl
    have hx : max (((0 : ℝ) + 0) / 2 - e) 0 = 0 := max_eq_right (by linarith)
    show (max ((weighted_sequence_term γ 0 i + 0) / 2 - e) 0 + max ((0 + 0) / 2 - e) 0) / 2 = 0
    rw [hp, hx]
    norm_num

theorem measurable_auxiliary_parameter {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => exists_uniform_auxiliary_parameters (γ μ) e N i := by
  induction N generalizing i with
  | zero => simp only [auxiliary_parameter_zero, Pi.zero_apply]; exact measurable_const
  | succ N ih =>
    have hp : Measurable fun μ => weighted_sequence_term (γ μ) (exists_uniform_auxiliary_parameters (γ μ) e N) i := by
      cases i with
      | zero => simp only [weighted_sequence_zero]; exact (ih 0).add (hγ.max measurable_const)
      | succ k => simp only [weighted_sequence_succ]; exact ih k
    have hx : Measurable fun μ => max ((weighted_sequence_term (γ μ) (exists_uniform_auxiliary_parameters (γ μ) e N) i + exists_uniform_auxiliary_parameters (γ μ) e N i) / 2 - e) 0 :=
      (((hp.add (ih i)).div_const 2).sub_const e).max measurable_const
    have hy : Measurable fun μ => max ((exists_uniform_auxiliary_parameters (γ μ) e N i + exists_uniform_auxiliary_parameters (γ μ) e N (i + 1)) / 2 - e) 0 :=
      ((((ih i).add (ih (i + 1))).div_const 2).sub_const e).max measurable_const
    simp only [auxiliary_parameters_succ, exists_aeval_compatible_specialization, function_adjusted_bound, adjusted_scale_bound]
    exact (hx.add hy).div_const 2

theorem auxiliary_parameters_smul {γ : ℝ} (hγ : 0 ≤ γ) (N : ℕ) : exists_uniform_auxiliary_parameters γ 0 N = fun i => γ * exists_uniform_auxiliary_parameters 1 0 N i := by
  induction N with
  | zero => funext i; simp [auxiliary_parameter_zero]
  | succ N ih => rw [auxiliary_parameters_succ, auxiliary_parameters_succ, ih]; funext i; exact specialization_scale hγ _ i

theorem auxiliary_le_zero_error {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : exists_uniform_auxiliary_parameters γ e N i ≤ exists_uniform_auxiliary_parameters γ 0 N i := by
  induction N generalizing i with
  | zero => simp [auxiliary_parameter_zero]
  | succ N ih =>
    rw [auxiliary_parameters_succ, auxiliary_parameters_succ]
    exact (specialization_antitone_error he _ i).trans (specialization_mono ih i)

theorem auxiliary_sub_mul_error_le {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : exists_uniform_auxiliary_parameters γ 0 N i - e * N ≤ exists_uniform_auxiliary_parameters γ e N i := by
  induction N generalizing i with
  | zero => simp [auxiliary_parameter_zero]
  | succ N ih =>
    have hc : 0 ≤ e * N := mul_nonneg he (Nat.cast_nonneg N)
    have h1 := specialization_sub_const_le (γ := γ) hc (exists_uniform_auxiliary_parameters γ 0 N) i
    have h2 := specialization_mono (γ := γ) (e := 0) (om := fun k => exists_uniform_auxiliary_parameters γ 0 N k - e * N) (mem_domain_of_image_mem := exists_uniform_auxiliary_parameters γ e N)
      (fun k => by show exists_uniform_auxiliary_parameters γ 0 N k - e * N ≤ exists_uniform_auxiliary_parameters γ e N k; linarith [ih k]) i
    have h3 := specialization_sub_error_le (γ := γ) he (exists_uniform_auxiliary_parameters γ e N) i
    rw [auxiliary_parameters_succ, auxiliary_parameters_succ]
    push_cast
    linarith

theorem auxiliary_parameter_bounds_1 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 ≤ e) (N i : ℕ) :
    γ * exists_uniform_auxiliary_parameters 1 0 N i - e * N ≤ exists_uniform_auxiliary_parameters γ e N i ∧ exists_uniform_auxiliary_parameters γ e N i ≤ γ * exists_uniform_auxiliary_parameters 1 0 N i := by
  have hs : exists_uniform_auxiliary_parameters γ 0 N i = γ * exists_uniform_auxiliary_parameters 1 0 N i := by rw [auxiliary_parameters_smul hγ N]
  exact ⟨hs ▸ auxiliary_sub_mul_error_le he N i, hs ▸ auxiliary_le_zero_error he N i⟩

theorem abs_weighted_term_sub_le {γ γ' D : ℝ} {om mem_domain_of_image_mem : ℕ → ℝ} (h : ∀ i, |om i - mem_domain_of_image_mem i| ≤ D) (i : ℕ) :
    |weighted_sequence_term γ om i - weighted_sequence_term γ' mem_domain_of_image_mem i| ≤ D + |max γ 0 - max γ' 0| := by
  have hδ := abs_nonneg (max γ 0 - max γ' 0)
  cases i with
  | zero =>
    rw [weighted_sequence_zero, weighted_sequence_zero, show om 0 + max γ 0 - (mem_domain_of_image_mem 0 + max γ' 0) = (om 0 - mem_domain_of_image_mem 0) + (max γ 0 - max γ' 0) by ring]
    exact (abs_add_le _ _).trans (by linarith [h 0])
  | succ k => rw [weighted_sequence_succ, weighted_sequence_succ]; linarith [h k]

theorem abs_specialization_sub_le {γ γ' e D : ℝ} {om mem_domain_of_image_mem : ℕ → ℝ} (h : ∀ i, |om i - mem_domain_of_image_mem i| ≤ D) (i : ℕ) :
    |exists_aeval_compatible_specialization γ e om i - exists_aeval_compatible_specialization γ' e mem_domain_of_image_mem i| ≤ D + |max γ 0 - max γ' 0| / 4 := by
  have hp := abs_le.1 (abs_weighted_term_sub_le (γ := γ) (γ' := γ') h i)
  have h0 := abs_le.1 (h i)
  have h1 := abs_le.1 (h (i + 1))
  have m1 := (abs_max_sub_max_le_abs ((weighted_sequence_term γ om i + om i) / 2 - e) ((weighted_sequence_term γ' mem_domain_of_image_mem i + mem_domain_of_image_mem i) / 2 - e) 0).trans
    (abs_le.2 ⟨by linarith, by linarith⟩ :
      |(weighted_sequence_term γ om i + om i) / 2 - e - ((weighted_sequence_term γ' mem_domain_of_image_mem i + mem_domain_of_image_mem i) / 2 - e)| ≤ D + |max γ 0 - max γ' 0| / 2)
  have dot_product_singleton_words := (abs_max_sub_max_le_abs ((om i + om (i + 1)) / 2 - e) ((mem_domain_of_image_mem i + mem_domain_of_image_mem (i + 1)) / 2 - e) 0).trans
    (abs_le.2 ⟨by linarith, by linarith⟩ : |(om i + om (i + 1)) / 2 - e - ((mem_domain_of_image_mem i + mem_domain_of_image_mem (i + 1)) / 2 - e)| ≤ D)
  have h_loc_5042 := abs_le.1 m1
  have h_loc_23591 := abs_le.1 dot_product_singleton_words
  simp only [exists_aeval_compatible_specialization, function_adjusted_bound, adjusted_scale_bound]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem auxiliary_parameter_lipschitz {γ γ' e : ℝ} (he : 0 ≤ e) (N i : ℕ) :
    |exists_uniform_auxiliary_parameters γ e N i - exists_uniform_auxiliary_parameters γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| := by
  induction N generalizing i with
  | zero => simp [auxiliary_parameter_zero]
  | succ N ih =>
    rw [auxiliary_parameters_succ, auxiliary_parameters_succ]
    refine (abs_specialization_sub_le ih i).trans (le_of_eq ?_)
    push_cast
    ring

end com_125.RealMeasure_1.ArithmeticHypotheses
