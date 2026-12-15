module

public import P.PolynomialRelationCondition_M49949

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

variable {g : ℕ}

private lemma theta_exponential_translation {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    {u α' w β' b map_polynomial_family_comp v : Fin g → ℂ} (hw : w = u + α') (hb : map_polynomial_family_comp = β' + b)
    (wed_100 : v = τ *ᵥ α' + β' + b) :
    exp (Real.pi * I * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * (w ⬝ᵥ map_polynomial_family_comp)) =
      exp (Real.pi * I * (α' ⬝ᵥ τ *ᵥ α') + 2 * Real.pi * I * (α' ⬝ᵥ (β' + b))) *
        exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ v)) := by
  subst hw hb wed_100
  have hsym : α' ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ α' := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  rw [← exp_add]
  congr 1
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  linear_combination (Real.pi * I) * hsym

private lemma binary_index_lt_four_mul {m : ℕ} (hm : 0 < m) (a b : Fin 2) :
    m * ((a : ℕ) + 2 * (b : ℕ)) < 4 * m := by
  fin_cases a <;> fin_cases b <;> simp <;> omega

private def lift_theta_characteristic {m : ℕ} (hm : 0 < m) (e h : Der_100 g 2) :
    Der_100 g (4 * m) :=
  (fun j => ⟨m * ((e.1 j : ℕ) + 2 * (h.1 j : ℕ)), binary_index_lt_four_mul hm _ _⟩,
    fun j => ⟨m * ((e.2 j : ℕ) + 2 * (h.2 j : ℕ)), binary_index_lt_four_mul hm _ _⟩)

private def theta_shift_vector (τ : Matrix (Fin g) (Fin g) ℂ) (e : Der_100 g 2) : Fin g → ℂ :=
  τ *ᵥ (fun j => ((e.1 j : ℕ) : ℂ) / 4) + fun j => ((e.2 j : ℕ) : ℂ) / 4

private lemma multiindex_pair_coercion {m : ℕ} (hm : 0 < m) (e h : Der_100 g 2) :
    characteristic_multiindices (4 * m) (lift_theta_characteristic hm e h) = (fun j => (e.1 j : ℕ), fun j => (e.2 j : ℕ)) := by
  have key : ∀ a b : Fin 2, 4 * (m * ((a : ℕ) + 2 * (b : ℕ))) / (4 * m) % 2 = a := by
    intro a b
    rw [← mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    omega
  ext j
  · exact key (e.1 j) (h.1 j)
  · exact key (e.2 j) (h.2 j)

private lemma theta_index_quadruple_level {m : ℕ} (hm : 0 < m) (e h : Der_100 g 2) :
    theta_index_condition (4 * m) (lift_theta_characteristic hm e h) := by
  intro j
  refine ⟨⟨(e.1 j : ℕ) + 2 * (h.1 j : ℕ), ?_⟩, ⟨(e.2 j : ℕ) + 2 * (h.2 j : ℕ), ?_⟩⟩ <;>
    simp only [lift_theta_characteristic] <;> ring

private lemma theta_series_quarter_characteristic {m : ℕ} (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (e h : Der_100 g 2) :
    ∃ K : ℂ, K ≠ 0 ∧ theta_value_at_level (4 * m) τ (lift_theta_characteristic hm e h) =
      K * the_102 2 τ (theta_shift_vector τ e) h := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  set α' : Fin g → ℂ := fun j => ((e.1 j : ℕ) : ℂ) / 4
  set β' : Fin g → ℂ := fun j => ((e.2 j : ℕ) : ℂ) / 4
  set b : Fin g → ℂ := fun j => ((h.2 j : ℕ) : ℂ) / 2
  refine ⟨exp (Real.pi * I * (α' ⬝ᵥ τ *ᵥ α') + 2 * Real.pi * I * (α' ⬝ᵥ (β' + b))),
    exp_ne_zero _, ?_⟩
  unfold theta_value_at_level the_102
  rw [← tsum_mul_left]
  refine tsum_congr fun n => theta_exponential_translation hτ ?_ ?_ ?_
  · funext j
    simp only [lift_theta_characteristic, Pi.add_apply, α']
    push_cast
    field_simp
    ring
  · funext j
    simp only [lift_theta_characteristic, Pi.add_apply, Pi.zero_apply, β', b]
    push_cast
    field_simp
    ring
  · funext j
    simp only [theta_shift_vector, Pi.add_apply, α', β', b]
    push_cast
    ring

public theorem polynomial_elimination_condition_holds_2 : polynomial_degree_of_system_condition := by
  intro H g M hM h4 τ hτ
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by omega
  choose complexity_select_option aeval_factorization using fun e : Der_100 g 2 => H g τ hτ (theta_shift_vector τ e)
  refine ⟨Finset.univ.image fun e => lift_theta_characteristic hm e (complexity_select_option e), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hc
    exact theta_index_quadruple_level hm e (complexity_select_option e)
  · intro c hc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    rw [multiindex_pair_coercion]
    exact fun j => ⟨(e.1 j).isLt, (e.2 j).isLt⟩
  · intro c hc c' hc' hcc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc')
    rw [multiindex_pair_coercion, multiindex_pair_coercion, Prod.mk.injEq] at hcc
    have : e = e' := Prod.ext (funext fun j => Fin.ext (congrFun hcc.1 j))
      (funext fun j => Fin.ext (congrFun hcc.2 j))
    rw [this]
  · intro p hp
    let e : Der_100 g 2 := (fun j => ⟨p.1 j, (hp j).1⟩, fun j => ⟨p.2 j, (hp j).2⟩)
    refine ⟨lift_theta_characteristic hm e (complexity_select_option e), Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_univ e)), ?_⟩
    rw [multiindex_pair_coercion]
  · simp only [rank_condition_polynomial_1, map_prod, eval_X, period_coordinate_value]
    refine Finset.prod_ne_zero_iff.mpr fun c hc => ?_
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨K, hK, hθ⟩ := theta_series_quarter_characteristic hm hτ.1 e (complexity_select_option e)
    rw [hθ]
    exact mul_ne_zero hK (aeval_factorization e)

end w_arith.AbelianHeights_1
