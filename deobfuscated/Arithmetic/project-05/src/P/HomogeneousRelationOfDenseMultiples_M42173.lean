import P.ScaleParametersLe_M41383
import P.ExistsNormalizedGenericPoint_M31616

namespace NumberFieldPolynomials_6

open MvPolynomial NumberField Height Module Function Set

variable {ι B K : Type} [DecidableEq B] [Field K] {r : ℕ}

private theorem weight_single_apply_eq_sum (β : ι → B) (d : ι →₀ ℕ) (b : B) :
    Finsupp.weight (fun l => (Pi.single (β l) 1 : B → ℕ)) d b = ∑ l ∈ d.support,
      if b = β l then d l else 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem partial_eval_block {H : MvPolynomial (Fin r × ι) K} {k : Fin r → ℕ}
    (h : H.IsWeightedHomogeneous (fun l => Pi.single l.1 1) k) (x : Fin r → ι → K) (j : Fin r) :
    (aeval (fun v : Fin r × ι => if j = v.1 then X v.2 else C (x v.1 v.2)) H : MvPolynomial ι
      K).IsHomogeneous (k j) := by
  rw [H.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, ← h (mem_support_iff.1 hd), weight_single_apply_eq_sum, algebraMap_eq, Finsupp.prod]
  refine IsHomogeneous.C_mul (IsHomogeneous.prod _ _ _ fun v _ => ?_) _
  split_ifs
  · exact isHomogeneous_X_pow _ _
  · rw [← map_pow]
    exact isHomogeneous_C _ _

private theorem eval_update_eq (H : MvPolynomial (Fin r × ι) K) (x : Fin r → ι → K) (j : Fin r) (y : ι →
    K) :
    eval y (aeval (fun v : Fin r × ι => if j = v.1 then X v.2 else C (x v.1 v.2)) H : MvPolynomial ι
      K) =
      eval (fun v => update x j y v.1 v.2) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp, aeval_X, eval_X]
    congr 1
    split_ifs with wed_100
    · subst wed_100
      simp
    · simp [update_of_ne (Ne.symm wed_100)]

theorem block_polynomial_condition.sie_100 [Fintype B] {β : ι → B} {H : MvPolynomial ι K} (h : block_polynomial_condition β H)
    {κ : B → K}
    (hκ : ∀ b, κ b ≠ 0) (x : ι → K) : eval (fun l => κ (β l) * x l) H = 0 ↔ eval x H = 0 := by
  obtain ⟨k, hk⟩ := h
  have key : eval (fun l => κ (β l) * x l) H = (∏ b, κ b ^ k b) * eval x H := by
    rw [eval_eq, eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h1 : ∏ b, κ b ^ k b = ∏ l ∈ d.support, κ (β l) ^ d l := by
      rw [← hk (mem_support_iff.1 hd)]
      simp only [weight_single_apply_eq_sum, ← Finset.prod_pow_eq_pow_sum]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun l _ => ?_
      simp [pow_ite]
    simp only [mul_pow, Finset.prod_mul_distrib, h1]
    ring
  rw [key, mul_eq_zero, or_iff_right (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hκ b))]

theorem block_polynomial_condition.block_vanishing_transfer {S T : Set (ι → K)} {k : ℕ}
    (hST : ∀ (Q : MvPolynomial ι K) (n : ℕ), n ≤ k → Q.IsHomogeneous n → (∀ x ∈ S, eval x Q = 0) →
      ∀ x ∈ T, eval x Q = 0)
    {H : MvPolynomial (Fin r × ι) K} (h : block_polynomial_condition Prod.fst H) (hk : H.totalDegree ≤ k)
    (hS : ∀ x : Fin r → ι → K, (∀ j, x j ∈ S) → eval (fun v => x v.1 v.2) H = 0)
    (x : Fin r → ι → K) (hx : ∀ j, x j ∈ T) : eval (fun v => x v.1 v.2) H = 0 := by
  obtain ⟨m, hm⟩ := h
  rcases eq_or_ne H 0 with rfl | h0
  · simp
  have hle : ∀ j, m j ≤ k := fun j => by
    obtain ⟨d, hd⟩ := exists_coeff_ne_zero h0
    rw [← hm hd, weight_single_apply_eq_sum]
    refine le_trans ?_ ((le_totalDegree (mem_support_iff.2 hd)).trans hk)
    refine Finset.sum_le_sum fun l _ => ?_
    split_ifs <;> simp
  have key : ∀ (s : Finset (Fin r)) (x : Fin r → ι → K), (∀ j ∈ s, x j ∈ T) → (∀ j ∉ s, x j ∈ S) →
      eval (fun v => x v.1 v.2) H = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun x _ h2 => hS x fun j => h2 j (Finset.notMem_empty j)
    | insert j s hj ih =>
      intro x h1 h2
      have := hST _ _ (hle j) (partial_eval_block hm x j) (fun y hy =>
        ?_) (x j) (h1 j (Finset.mem_insert_self j s))
      · rwa [eval_update_eq, update_eq_self] at this
      · rw [eval_update_eq]
        refine ih _ (fun i hi => ?_) fun i hi => ?_
        · rw [update_of_ne (by rintro rfl; exact hj hi)]
          exact h1 i (Finset.mem_insert_of_mem hi)
        · rcases eq_or_ne i j with rfl | hij
          · rwa [update_self]
          · rw [update_of_ne hij]
            exact h2 i (by simp [hij, hi])
  exact key Finset.univ x (fun j _ => hx j) fun j hj => absurd (Finset.mem_univ j) hj

theorem block_polynomial_condition.exists_nonzero_multihomogeneous_eval [Infinite K] {A : Type} {p : A → ι → K}
    (hp : ∀ (Q : MvPolynomial ι K) (n : ℕ), Q.IsHomogeneous n → (∀ a, eval (p a) Q = 0) → Q = 0)
    {H : MvPolynomial (Fin r × ι) K} (h : block_polynomial_condition Prod.fst H) (h0 : H ≠ 0) :
    ∃ a : Fin r → A, eval (fun v => p (a v.1) v.2) H ≠ 0 := by
  by_contra eva_108
  push Not at eva_108
  refine h0 (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine h.block_vanishing_transfer (S := range p) (T := univ) (fun Q n _ hQ hz z _ =>
    ?_) le_rfl (fun x hx => ?_)
    (fun j l => y (j, l)) fun _ => mem_univ _
  · rw [hp Q n hQ fun a => hz _ (mem_range_self a), map_zero]
  · choose a ha using hx
    simpa only [ha] using eva_108 a

end NumberFieldPolynomials_6

section

open ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open NumberFieldPolynomials_6 NumberFieldPolynomials_2 MvPolynomial NumberField Height Module Function Set

theorem card_relation_witnesses (g N : ℕ) : Fintype.card (paired_residue_indices (Fin g) N) = N ^ (2 * g) := by
  simp [two_mul, pow_add]

section
variable {ι B L : Type} [DecidableEq B] [Field L]

private theorem block_condition_map (i : L →+* ℂ) {β : ι → B} {Q : MvPolynomial ι L} (h : block_polynomial_condition β Q) :
    block_polynomial_condition β (map i Q) :=
  let _ := i.toAlgebra
  h.map i

private theorem homogeneous_eval_map_eq_zero_iff [Fintype B] (i : L →+* ℂ) {β : ι → B} {Q : MvPolynomial ι L}
    (h : block_polynomial_condition β Q) {κ : B → ℂ}
    (hκ : ∀ b, κ b ≠ 0) (x : ι → L) :
      eval (fun l => κ (β l) * i (x l)) (map i Q) = 0 ↔ eval x Q = 0 := by
  rw [(block_condition_map i h).sie_100 hκ]
  exact .trans (by rw [map_eval]; rfl) (_root_.map_eq_zero i)

theorem is_etale_polynomial_presentation.hom_103 {i : L →+* ℂ} {x : ι → L} {p : ι → ℂ} (h : is_etale_polynomial_presentation i x p)
    {Q : MvPolynomial ι L} {n : ℕ} (hQ : Q.IsHomogeneous n) :
      eval p (map i Q) = 0 ↔ eval x Q = 0 := by
  obtain ⟨κ, hκ, rfl⟩ := h
  exact homogeneous_eval_map_eq_zero_iff i (single_block_iff_homogeneous.2 ⟨n, hQ⟩) (κ := fun _ => κ) (fun _ => hκ) x

end

variable {g N M c d k r : ℕ} {L : Type} [Field L] [NumberField L] {z : AlgebraicPeriodData g M L}
  {f : Option (Fin g) → paired_residue_indices (Fin g) N} {ρ : paired_residue_indices (Fin g) N →
    (Fin d → Option (Option (Fin g))) → L}

theorem simultaneous_nonvanishing_at_generic_points.theta_coordinate_products (h : simultaneous_nonvanishing_at_generic_points) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (h_mem_2487 : is_period_matrix Ω) (hN : Even N) (hM : M ≠ 0)
    (hk : N * k.factorial ∣ M) {J : Type} (s : Finset J) (H : J →
      MvPolynomial (Fin r × paired_residue_indices (Fin g) N) ℂ)
    (hs : ∑ j ∈ s, (H j).totalDegree ≤ k) (hH : ∀ j ∈ s, block_polynomial_condition Prod.fst (H j) ∧
      ∃ a : Fin r → period_coordinate_space (Fin g), eval (fun v => exi_109 N Ω (a v.1) v.2) (H j) ≠ 0) :
    ∃ l : Fin r → _, ∀ j ∈ s, eval (fun v => exi_109 N Ω (torsion_card_le_degree_pow M (l v.1)) v.2) (H j) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ := h g N M k r Ω (s.image H) h_mem_2487 hN hM hk
    ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans hs)
      (Finset.forall_mem_image.2 hH)
  exact ⟨l, fun j hj => hl _ (Finset.mem_image_of_mem H hj)⟩

variable (z f ρ) in
def relation_coordinate_set : Set (paired_residue_indices (Fin g) N → L) :=
  {x | ∃ l, is_etale_polynomial_presentation z.i x (exi_109 N z.Ω (torsion_card_le_degree_pow M l)) ∧ logHeight x ≤ logHeight z.y ∧
    ∀ b ∉ range f, eval x (pderiv b (exists_local_hypersurface_presentation f b (ρ b))) ≠ 0}

theorem homogeneous_vanishing_criterion (hT : etale_presentation_with_log_height_bound) (hD : simultaneous_nonvanishing_at_generic_points) (hN : Even N) (hM : M ≠ 0)
    {a : ℕ}
    (hk : N * k.factorial ∣ M) (ha : a + r * N ^ (2 * g) * d ≤ k)
    (hf : ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (exi_109 N z.Ω a ∘ f) Q = 0) → Q = 0)
    (hρ : ∀ b ∉ range f, ∃ a, eval (exi_109 N z.Ω a) (pderiv b (map z.i (exists_local_hypersurface_presentation f b (ρ b)))) ≠ 0) :
    NumberFieldPolynomials_6.point_set_condition r a f (relation_coordinate_set z f ρ) := by
  classical
  intro S hS h
  have hom (b) : (pderiv b (exists_local_hypersurface_presentation f b (ρ b))).IsHomogeneous (d - 1) :=
    (local_polynomial_homogeneous b (ρ b)).pderiv
  have d₁ (H : MvPolynomial (Fin r × Option (Fin g)) L) :
      (rename (Prod.map id f) (map z.i H)).totalDegree ≤ H.totalDegree :=
    (totalDegree_rename_le _ _).trans (Finset.sup_mono (support_map_subset _ _))
  have d₂ (v : Fin r × paired_residue_indices (Fin g) N) :
      (rename (Prod.mk v.1) (map z.i (pderiv v.2 (exists_local_hypersurface_presentation f v.2 (ρ v.2))))).totalDegree ≤ d :=
    (totalDegree_rename_le _ _).trans (((hom v.2).map z.i).totalDegree_le.trans (Nat.sub_le _ _))
  obtain ⟨l, hl⟩ := hD.theta_coordinate_products z.exi_130 hN hM hk
    (S.disjSum (Finset.univ.filter fun v : Fin r × paired_residue_indices (Fin g) N => v.2 ∉ range f))
    (Sum.elim (fun H => rename (Prod.map id f) (map z.i H))
      fun v => rename (Prod.mk v.1) (map z.i (pderiv v.2 (exists_local_hypersurface_presentation f v.2 (ρ v.2))))) (by
      rw [Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      refine (add_le_add ((Finset.sum_le_sum fun H _ => d₁ H).trans hS)
        ((Finset.sum_le_card_nsmul _ _ d fun v _ => d₂ v).trans (Nat.mul_le_mul_right d ?_))).trans
          ha
      exact (Finset.card_le_univ _).trans_eq (by
        rw [Fintype.card_prod, card_relation_witnesses, Fintype.card_fin])) (by
      rintro (H | v) m
      · obtain ⟨h0, hb⟩ := h H (Finset.inl_mem_disjSum.1 m)
        obtain ⟨a, ha⟩ :=
          (block_condition_map z.i hb).exists_nonzero_multihomogeneous_eval (p := fun a => exi_109 N z.Ω a ∘ f) hf
          ((map_ne_zero_iff _ (map_injective z.i z.i.injective)).2 h0)
        exact ⟨(block_condition_map z.i hb).rename (φ := Prod.map id f) (β' := Prod.fst) id fun _ => rfl, a,
          by rwa [Sum.elim_inl, eval_rename]⟩
      · obtain ⟨a, ha⟩ := hρ v.2 (Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 m)).2
        refine ⟨(single_block_iff_homogeneous.2 ⟨_, (hom v.2).map z.i⟩).rename (φ := Prod.mk v.1) (β' :=
          Prod.fst) (fun _ => v.1)
          fun _ => rfl, fun _ => a, ?_⟩
        rwa [Sum.elim_inr, eval_rename, ← pderiv_map])
  choose x hx hh using fun j => hT g N M L z hM ((dvd_mul_right _ _).trans hk) (l j)
  refine ⟨x, fun j => ⟨l j, hx j, hh j, fun b hb => mt ((hx j).hom_103 (hom b)).2 ?_⟩,
    fun H m => ?_⟩
  · have := hl (.inr (j, b)) (Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hb⟩))
    rwa [Sum.elim_inr, eval_rename] at this
  · have := hl (.inl H) (Finset.inl_mem_disjSum.2 m)
    choose κ hκ e using hx
    rw [Sum.elim_inl, eval_rename] at this
    refine mt (homogeneous_eval_map_eq_zero_iff z.i (h H m).2 hκ _).2 fun o => this ?_
    rw [← o]
    exact congrArg (MvPolynomial.eval · (map z.i H)) (funext fun v => congrFun (e v.1) (f v.2))

theorem nonsingular_of_mem_coordinate_set (hK : arithmetic_polynomial_condition_8) (hI : level_dimension_condition g N) (hH : uniform_dimension_bound_2 g N M c)
    (hρ : ∀ b ∉ range f, ∀ a, eval (exi_109 N z.Ω a) (map z.i (exists_local_hypersurface_presentation f b (ρ b))) = 0)
    {x : paired_residue_indices (Fin g) N → L} (hx : x ∈ relation_coordinate_set z f ρ) :
    Isn_100 f (fun b => exists_local_hypersurface_presentation f b (ρ b)) x ∧ logHeight x ≤ logHeight z.y ∧
      ∀ v, Dua_100 f (fun b => exists_local_hypersurface_presentation f b (ρ b)) x v →
        (g + 2) * logHeight z.y - c * finrank ℚ L ≤ logHeight (min_115 v) := by
  obtain ⟨l, hl, hh, hs⟩ := hx
  have h (b) (hb : b ∉ range f) :
    eval x (exists_local_hypersurface_presentation f b (ρ b)) = 0 ∧ eval x (pderiv b (exists_local_hypersurface_presentation f b (ρ b))) ≠ 0 :=
    ⟨(hl.hom_103 (local_polynomial_homogeneous b (ρ b))).1 (hρ b hb _), hs b hb⟩
  refine ⟨nonsingular_local_coordinates h, hh, fun v wed_100 => sub_le_iff_le_add.2 (hH L z l _ ?_)⟩
  obtain ⟨κ, hκ, e⟩ := hl
  have := hypersurface_derivative_relation z.i hκ h wed_100 (valuation_comparison_of_linear_forms N z.Ω (torsion_card_le_degree_pow M l)) fun b hb j => by
    rw [← e, ← map_hypersurface_presentation]
    exact hK g N d z.Ω _ z.exi_130 ((local_polynomial_homogeneous b (ρ b)).map z.i) (hρ b hb) _ j
  exact ⟨_, fun o => hI z.Ω z.exi_130 (torsion_card_le_degree_pow M l) (this.trans (by rw [o, zero_smul])), this⟩

theorem field_bound_of_factorial_dvd {e : ℕ → ℕ} {k C : ℕ → ℕ → ℕ} (hC : degree_coefficient_bounds e C) (hK : arithmetic_polynomial_condition_8)
    (hT : etale_presentation_with_log_height_bound) (hD : simultaneous_nonvanishing_at_generic_points) (hE : arithmetic_system_condition k) (h2 : Even N) (hI : level_dimension_condition g N)
    (hM : M ≠ 0) (hd : N * (residue_degree_eq_finrank_of_surjective e (k g N) g N).factorial ∣ M) (hH : uniform_dimension_bound_2 g N M c) :
    period_log_height_discriminant_bound g M fun d => bound e (matrix_card_bound_1 (k g N) g N) * (c + 1) * d +
      ∑ n ∈ Finset.range (bound e (matrix_card_bound_1 (k g N) g N)), C n d := by
  intro L _ _ z
  obtain ⟨f, d, ρ, hk, hf, hz, hρ⟩ := hE g N M L z h2 hI hM
    ((Nat.mul_dvd_mul_left N (Nat.factorial_dvd_factorial (Nat.le_add_left _ _))).trans hd)
  generalize k g N = k at hd hk hz ⊢
  have inj : Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (hf _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have int_109 : Fintype.card (paired_residue_indices (Fin g) N × (Fin d → Option (Option (Fin g)))) ≤ projective_weight k g
    N := by
    rw [Fintype.card_prod, card_relation_witnesses, Fintype.card_fun, Fintype.card_option, Fintype.card_option,
      Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  have h := nonsingular_coordinate_bound_1 (n := matrix_card_bound_1 k g N) (r := weighted_product_bound_2 k g N) (R := exists_universal_chart_overlap d f)
    (z := fun s : _ × _ => ρ s.1 s.2) hC inj (by rw [card_relation_witnesses, matrix_card_bound_1]; omega) (by
      rw [matrix_card_bound_1]; omega)
    (fun b _ => projective_chart_condition (by rw [matrix_card_bound_1]; omega) b) (logHeight_nonneg z.y)
    (fun x hx => by
      simp only [chart_eval_eq_local_presentation]
      exact nonsingular_of_mem_coordinate_set hK hI hH (fun b hb => by rw [map_hypersurface_presentation]; exact (hρ b hb).1) hx)
    (homogeneous_vanishing_criterion hT hD h2 hM hd (by
      have := Nat.mul_le_mul_left (weighted_product_bound_2 k g N * N ^ (2 * g)) hk
      rw [residue_degree_eq_finrank_of_surjective]
      omega) hf fun b hb => by rw [map_hypersurface_presentation]; exact (hρ b hb).2)
  have hr : (weighted_product_bound_2 k g N : ℝ) ≤ bound e (matrix_card_bound_1 k g N) :=
    Nat.cast_le.2 (le_trans (by rw [matrix_card_bound_1]; omega) (scale_parameters_le e _))
  have hc : (weighted_product_bound_2 k g N : ℝ) = (projective_weight k g N + 1) * k + 2 := by rw [weighted_product_bound_2]; push_cast; rfl
  have h1 : 0 ≤ Real.log |(discr L : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L))
  have h3 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 int_109) 1) hz (logHeight_nonneg _) (by
    positivity)
  have h4 : (weighted_product_bound_2 k g N : ℝ) * (c + 1) * finrank ℚ L ≤
      bound e (matrix_card_bound_1 k g N) * (c + 1) * finrank ℚ L * (1 + Real.log |(discr L : ℝ)|) :=
    le_trans (by gcongr) (le_mul_of_one_le_right (by positivity) (by linarith))
  rw [Fintype.card_option, Fintype.card_fin] at h
  rw [Nat.cast_add, add_mul]
  push_cast at h h4 ⊢
  rw [hc] at h h4
  have : (0 : ℝ) ≤ finrank ℚ L := by positivity
  linarith

theorem computable_matrix_entries {k : ℕ → ℕ → ℕ} (hk : Computable₂ k) :
    (Computable fun p : ℕ × ℕ => weighted_product_bound_2 (k p.1 p.2) p.1 p.2) ∧
      Computable fun p : ℕ × ℕ => matrix_card_bound_1 (k p.1 p.2) p.1 p.2 := by
  have hk : Computable fun p : ℕ × ℕ => k p.1 p.2 := hk
  have h₁ : Computable fun p : ℕ × ℕ => projective_weight (k p.1 p.2) p.1 p.2 := by
    unfold projective_weight
    fun_prop
  have h₂ : Computable fun p : ℕ × ℕ => weighted_product_bound_2 (k p.1 p.2) p.1 p.2 :=
    IntegerArithmetic_1.computable_pointwise_add_2 (IntegerArithmetic_1.computable_mul_3
      (IntegerArithmetic_1.computable_pointwise_add_2 h₁ (.const 1)) hk) (.const 2)
  exact ⟨h₂, IntegerArithmetic_1.computable_pointwise_add_2 (IntegerArithmetic_1.computable_pointwise_add_2
    (IntegerArithmetic_1.computable_pointwise_add_2 (IntegerArithmetic_1.computable_pointwise_add_2 h₁
    (IntegerArithmetic_1.computable_mul_3 h₂ (by fun_prop))) h₂) hk) (.const 1)⟩

theorem exists_supported_symplectic_reduction : polynomial_relation_condition_1 := by
  intro e k
  refine ⟨fun g N => (residue_degree_eq_finrank_of_surjective e (k g N) g N).factorial - 1, fun g N =>
    bound e (matrix_card_bound_1 (k g N) g N),
    fun he hk => ?_, fun C hC hK hT hD hE g N c hN h2 hI hH => ?_⟩
  · obtain ⟨h₁, h₂⟩ := computable_matrix_entries hk
    have h₃ := (computable_field_bound_of_components he).comp h₂
    have h₄ : Computable fun p : ℕ × ℕ => residue_degree_eq_finrank_of_surjective e (k p.1 p.2) p.1 p.2 :=
      IntegerArithmetic_1.computable_pointwise_add_2 (IntegerArithmetic_1.computable_pointwise_add_2 h₃
        (IntegerArithmetic_1.computable_mul_3 (IntegerArithmetic_1.computable_mul_3 h₁ (by
          fun_prop)) hk)) hk
    exact ⟨IntegerArithmetic_1.computable_nat_sub_1 (IntegerArithmetic_1.computable_factorial_2 h₄) (.const 1), h₃⟩
  · exact field_bound_of_factorial_dvd hC hK hT hD hE h2 hI (mul_ne_zero hN (Nat.succ_ne_zero _))
      (by rw [Nat.sub_add_cancel (Nat.factorial_pos _)]) hH

end NumberFieldEmbeddings_1

end
