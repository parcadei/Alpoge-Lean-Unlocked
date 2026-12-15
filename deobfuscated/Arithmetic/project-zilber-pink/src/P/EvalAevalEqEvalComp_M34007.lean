module
public import P.LinearFormsOfMatrix_M71376

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

private theorem eval_aeval_eq_eval_comp_2 {ι : Type} {d : ℕ} (f : Fin d → MvPolynomial ι ℂ) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval f R) = eval (fun j => eval x (f j)) R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp]

private theorem finite_coordinate_fiber {ι : Type} [Fintype ι] {d : ℕ} {P : Ideal (MvPolynomial ι ℂ)}
    {coord : Fin d → MvPolynomial ι ℂ} (hc : coordinate_ideal_condition_3 P coord) (s : Fin d → ℂ) :
    (coordinate_fiber_2 P coord s).Finite := by
  classical
  choose E h_loc_3361 hE using hc.2
  refine Set.Finite.subset (Set.Finite.pi (t := fun i => {y : ℂ | y ∈
    ((E i).map (MvPolynomial.eval s)).roots}) fun i => Multiset.finite_toSet _) ?_
  intro x hx i _
  have hxs : (fun j => eval x (coord j)) = s := funext hx.2
  have h0 := hE i x hx.1
  rw [hxs, chart_pair_evaluation] at h0
  exact (Polynomial.mem_roots ((h_loc_3361 i).map _).ne_zero).2 h0

private theorem exists_linear_form_inj_on_finite {ι : Type} [Fintype ι] {S : Set (ι → ℂ)} (hS : S.Finite) :
    ∃ b : ι → ℂ, Set.InjOn (fun x => eval x (∑ i, C (b i) * X i)) S := by
  classical
  have : (ae (volume : Measure (ι → ℂ))).NeBot := ae_neBot.2 fun h =>
    isOpen_univ.measure_ne_zero (volume : Measure (ι → ℂ)) Set.univ_nonempty (by simp [h])
  have h_loc_13536 : ∀ v : ι → ℂ, v ≠ 0 → ∀ᵐ b : ι → ℂ, ∑ i, b i * v i ≠ 0 := by
    intro v wed_100
    let L : (ι → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun b => ∑ i, b i * v i
        map_add' := fun b c => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c b => by simp [Finset.mul_sum, mul_assoc] }
    have hL : (LinearMap.ker L).restrictScalars ℝ ≠ ⊤ := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 wed_100
      intro htop
      have hmem : (Pi.single i 1 : ι → ℂ) ∈ (LinearMap.ker L).restrictScalars ℝ := htop ▸ trivial
      have : L (Pi.single i 1) = 0 := hmem
      simp [L, Pi.single_apply] at this
      exact hi this
    rw [ae_iff]
    have h0 := Measure.addHaar_submodule (volume : Measure (ι → ℂ)) _ hL
    convert h0 using 2
    ext b
    simp [L]
  have szp_100 : ∀ᵐ b : ι → ℂ, ∀ q ∈ S ×ˢ S, q.1 ≠ q.2 → ∑ i, b i * (q.1 i - q.2 i) ≠ 0 := by
    rw [Filter.eventually_all_finite (hS.prod hS)]
    intro q _
    by_cases hq : q.1 = q.2
    · exact Filter.Eventually.of_forall fun _ h => (h hq).elim
    · filter_upwards [h_loc_13536 (q.1 - q.2) (sub_ne_zero.2 hq)] with b hb _
      simpa using hb
  obtain ⟨b, hb⟩ := szp_100.exists
  refine ⟨b, fun x hx y hy hxy => by_contra fun eva_108 => hb (x, y) ⟨hx, hy⟩ eva_108 ?_⟩
  simp only [map_sum, map_mul, eval_C, eval_X] at hxy
  simp only [mul_sub, Finset.sum_sub_distrib, hxy, sub_self]

private theorem ae_volume_ne_bot (ι : Type) [Fintype ι] (d : ℕ) :
    (ae (volume : Measure (Fin d → ι → ℂ))).NeBot :=
  ae_neBot.2 fun h => by
    have h1 := congrArg (fun μ : Measure (Fin d → ι → ℂ) => μ Set.univ) h
    simp only [Measure.coe_zero, Pi.zero_apply] at h1
    rw [volume_pi, Measure.pi_univ] at h1
    exact (Finset.prod_ne_zero_iff.2 fun i _ =>
      isOpen_univ.measure_ne_zero (volume : Measure (ι → ℂ)) Set.univ_nonempty) h1

public theorem polynomial_measure_of_haar_evaluation : polynomial_measure_condition_2 := by
  intro h_arg_9474 hA hB hC hD hE hF hG ι _ P hP h p hp h_loc_4681 E _ _ _ Φ V w₀ hV hw₀ hΦ hinj h_loc_22151 h_loc_2179
    hcov
  have hcov' : ∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U := by
    rw [h_loc_22151]; exact hcov
  have h_mem_8 : h ∉ P := fun hm => h_loc_4681 ((mem_zeroLocus_iff.1 hp) h hm)
  obtain ⟨d, h_loc_21800, h_arg_399⟩ := h_arg_9474 ι P hP h h_mem_8
  have hrank := hC ι P h d h_loc_21800 hP h_arg_399 E Φ V w₀ hV hw₀ hΦ hinj h_loc_2179 hcov'
  have hdisc : aeval h_loc_21800.coord h_loc_21800.scaled_ball_mean_le_integral ∉ P := h_arg_399.2.2.2.1 _ h_arg_399.2.2.1
  have hg : h * aeval h_loc_21800.coord h_loc_21800.scaled_ball_mean_le_integral ∉ P := fun hm =>
    (hP.mem_or_mem hm).elim h_mem_8 hdisc
  have := ae_volume_ne_bot ι d
  obtain ⟨a, harnack_imaginary_part, polynomial_differentiation, analytic_germ_condition_holds, ha4⟩ := ((hD ι P h d h_loc_21800 hP h_arg_399).and
    ((hE ι P h d h_loc_21800 hP h_arg_399 _ p hg).and ((hF ι P h d h_loc_21800 hP h_arg_399 p).and
      (hG ι P d E Φ V w₀ hV hw₀ hΦ hinj h_loc_2179 hcov' hrank)))).exists
  rw [h_loc_22151] at ha4
  have hlo_168 : ∀ x ∈ coordinate_fiber_2 P (linear_forms_of_matrix a) (fun j => eval p (linear_forms_of_matrix a j)),
      coordinate_fiber_point_condition P (linear_forms_of_matrix a) x ∧ eval x h ≠ 0 := by
    intro x hx
    by_cases hxp : x = p
    · subst hxp
      exact ⟨ha4, h_loc_4681⟩
    · have hgx : eval x (h * aeval h_loc_21800.coord h_loc_21800.scaled_ball_mean_le_integral) ≠ 0 := fun h0 => hxp (polynomial_differentiation x hx h0)
      rw [map_mul] at hgx
      obtain ⟨hx1, hx2⟩ := mul_ne_zero_iff.1 hgx
      refine ⟨analytic_germ_condition_holds x hx hxp ?_, hx1⟩
      rwa [eval_aeval_eq_eval_comp_2] at hx2
  obtain ⟨b, hb⟩ := exists_linear_form_inj_on_finite (finite_coordinate_fiber harnack_imaginary_part
    (fun j => eval p (linear_forms_of_matrix a j)))
  obtain ⟨𝒢, -, -, h𝒢, h_arg_2996⟩ := hA ι P hP h d (linear_forms_of_matrix a) _ p harnack_imaginary_part hp
    (fun x hx => (hlo_168 x hx).2) hb (hB ι P d (linear_forms_of_matrix a) p harnack_imaginary_part hp fun x hx => (hlo_168 x hx).1)
  exact ⟨d, 𝒢, h𝒢, h_arg_2996⟩

end w_arith.AbelianHeights_1
