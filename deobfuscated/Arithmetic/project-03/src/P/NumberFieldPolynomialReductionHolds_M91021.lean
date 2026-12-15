module
public import P.SelectedPolynomialValues_M28522
public import P.FiniteMulSupportVectorNorm_M62835
public import P.FormHeightNonneg_M52458

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

variable {K : Type} [Field K]

private theorem sup_restricted_coordinates_le (g : K → ℝ) {n r : ℕ} (α : Fin n → K) (f : Fin r → Fin n) :
    ⨆ j : Fin (r + 1), g ((Fin.cons 1 (α ∘ f) : Fin (r + 1) → K) j) ≤
      ⨆ j : Fin (n + 1), g ((Fin.cons 1 α : Fin (n + 1) → K) j) := by
  have hb := (Set.finite_range fun j : Fin (n + 1) => g ((Fin.cons 1 α : Fin (n + 1) → K) j)).bddAbove
  refine ciSup_le fun j => ?_
  refine Fin.cases ?_ (fun j' => ?_) j
  · exact le_ciSup_of_le hb 0 (by simp)
  · exact le_ciSup_of_le hb (f j').succ (by simp)

variable [NumberField K]

private theorem form_height_comp_le {n r : ℕ} (α : Fin n → K) (f : Fin r → Fin n) : formHeight_1 (α ∘ f) ≤ formHeight_1 α :=
  linear_forms_local_bound _ _ (fun w => sup_restricted_coordinates_le (fun y => w y) α f)
    (fun v => sup_restricted_coordinates_le (fun y => v y) α f)

private theorem abc_polynomial_bound_nonneg {n : ℕ} (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K) : 0 ≤ abc_polynomial_bound e α P :=
  add_nonneg (form_height_nonneg_1 α) (Finset.sum_nonneg fun i _ => form_height_nonneg_1 _)

private theorem abc_bound_comp_injective_le {n r : ℕ} (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K)
    {f : Fin r → Fin n} (hf : Function.Injective f) : abc_polynomial_bound e (α ∘ f) (P ∘ f) ≤ abc_polynomial_bound e α P := by
  classical
  unfold abc_polynomial_bound
  have h1 := form_height_comp_le α f
  have h2 : ∑ j, formHeight_1 (fun i : Fin (e + 1) => ((P ∘ f) j).coeff i) ≤
      ∑ i, formHeight_1 (fun j : Fin (e + 1) => (P i).coeff j) := by
    have has_fderiv_at_im_of_has_deriv_at := Finset.sum_image (s := Finset.univ) (g := f)
      (f := fun i => formHeight_1 (fun j : Fin (e + 1) => (P i).coeff j)) (fun a _ b _ h => hf h)
    simp only [Function.comp_apply] at has_fderiv_at_im_of_has_deriv_at ⊢
    rw [← has_fderiv_at_im_of_has_deriv_at]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => form_height_nonneg_1 _)
  linarith

private theorem polynomial_relation_height_bound {R : ℕ → ℕ → ℕ → ℕ} (hR : abc_bound_condition_2 R) {n e d : ℕ}
    (hd : Module.finrank ℚ K = d) (α : Fin n → K) (P : Fin n → Polynomial K) (hα : abc_tuple_condition α)
    (exists_weighted_homogeneous_monic_relation : ∀ i, (P i).natDegree ≤ e) {k : ℕ}
    (hk : ((polynomial_degree_bound_9 R n e d : ℝ) + 1) * (1 + abc_polynomial_bound e α P + Real.log |(discr K : ℝ)|) ≤ k)
    {r : ℕ} (g : Fin r → Fin n) (hg : Function.Injective g) (eva_108 : ∀ j, (P (g j)).eval (k : K) ≠ 0)
    (hr : 0 < r) : ∑ j, (P (g j)).eval (k : K) * α (g j) ^ k ≠ 0 := by
  intro h0
  have hα' : abc_tuple_condition (α ∘ g) :=
    ⟨fun j => hα.1 _, fun i j hij q hq => hα.2 _ _ (hg.ne hij) q hq⟩
  have hb := hR r e d K hd (α ∘ g) (P ∘ g) hα' (fun j => exists_weighted_homogeneous_monic_relation _) (k : ℤ)
    (by simpa [Function.comp_apply, zpow_natCast] using h0) ⟨⟨0, hr⟩, by simpa using eva_108 _⟩
  have hb' : (k : ℝ) ≤ R r e d * (1 + abc_polynomial_bound e (α ∘ g) (P ∘ g) + Real.log |(discr K : ℝ)|) :=
    le_trans (le_of_eq (by simp)) hb
  have hrn : r ≤ n := by simpa using Fintype.card_le_of_injective g hg
  have h_le_8075 : (R r e d : ℝ) ≤ polynomial_degree_bound_9 R n e d := by
    exact_mod_cast Finset.le_sup (f := fun n' => R n' e d) (Finset.mem_range.2 (by omega))
  have hH := abc_bound_comp_injective_le e α P hg
  have h_ne_zero_173 := abc_polynomial_bound_nonneg e (α ∘ g) (P ∘ g)
  have hD := log_abs_number_field_discr_nonneg_1 (K := K)
  have h1 : (R r e d : ℝ) * (1 + abc_polynomial_bound e (α ∘ g) (P ∘ g) + Real.log |(discr K : ℝ)|) ≤
      polynomial_degree_bound_9 R n e d * (1 + abc_polynomial_bound e α P + Real.log |(discr K : ℝ)|) :=
    mul_le_mul h_le_8075 (by linarith) (by linarith) (Nat.cast_nonneg _)
  nlinarith

theorem number_field_polynomial_reduction_holds : selected_values_exponent_criterion := by
  classical
  intro R hR K _ _ n e d hd α P hα exists_weighted_homogeneous_monic_relation k hk hex
  set S := Finset.univ.filter fun i => (P i).eval (k : K) ≠ 0 with hS
  let ι : Fin S.card → Fin n := fun l => (S.equivFin.symm l : Fin n)
  have hι : Function.Injective ι := Subtype.val_injective.comp S.equivFin.symm.injective
  have eva_108 : ∀ l, (P (ι l)).eval (k : K) ≠ 0 := fun l => (Finset.mem_filter.1 (S.equivFin.symm l).2).2
  have hsub : ∀ J : Finset (Fin S.card), J.Nonempty → ∑ l ∈ J, selected_polynomial_values α P ι k l ≠ 0 := by
    intro J blo_104
    have h := polynomial_relation_height_bound hR hd α P hα exists_weighted_homogeneous_monic_relation hk (fun j => ι (J.equivFin.symm j))
      (hι.comp (Subtype.val_injective.comp J.equivFin.symm.injective)) (fun j => eva_108 _)
      (Finset.card_pos.2 blo_104)
    have heq : ∑ j, (P (ι (J.equivFin.symm j))).eval (k : K) * α (ι (J.equivFin.symm j)) ^ k =
        ∑ l ∈ J, selected_polynomial_values α P ι k l := by
      rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp J.equivFin.symm]
      rfl
    rwa [heq] at h
  have hsum : ∑ i, (P i).eval (k : K) * α i ^ k = ∑ l, selected_polynomial_values α P ι k l := by
    rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => (P i).eval (k : K) ≠ 0)
      (fun i _ h hz => h (by rw [hz, zero_mul]))]
    rw [← hS, ← Finset.sum_coe_sort S, ← Equiv.sum_comp S.equivFin.symm]
    rfl
  obtain ⟨i₀, hi₀⟩ := hex
  have h_mem_2017 : i₀ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨i₀, h_mem_2017⟩
  have hu : ∑ l, selected_polynomial_values α P ι k l ≠ 0 := hsub Finset.univ ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  refine ⟨S.card, ι, hι, eva_108, fun i hi => ⟨S.equivFin ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩,
    by simp [ι]⟩, hsum, fun l => mul_ne_zero (eva_108 l) (pow_ne_zero _ (hα.1 _)), hu, ?_⟩
  set y := selected_polynomial_values α P ι k with hy
  set x : Fin (S.card + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
  intro I hI h_loc_15040
  set J := Finset.univ.filter fun l : Fin S.card => l.succ ∈ I with blo_104
  have hsplit : ∑ i ∈ I, x i = (if (0 : Fin (S.card + 1)) ∈ I then -(∑ l, y l) else 0) + ∑ l ∈ J, y l := by
    have h1 : ∑ i ∈ I, x i = ∑ i, if i ∈ I then x i else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Fin.sum_univ_succ, blo_104, Finset.sum_filter]
    simp only [hx, Fin.cons_zero, Fin.cons_succ]
  rw [hsplit]
  by_cases h0 : (0 : Fin (S.card + 1)) ∈ I
  ·
    rw [if_pos h0]
    obtain ⟨i, hi⟩ : ∃ i, i ∉ I := by
      by_contra h
      push_neg at h
      exact h_loc_15040 (Finset.eq_univ_of_forall h)
    have mul_vec_mem_kernel : i ≠ 0 := fun h => hi (h ▸ h0)
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 mul_vec_mem_kernel
    have hc : (Jᶜ).Nonempty := ⟨l, by simp [blo_104, hi]⟩
    have hcomp := Finset.sum_add_sum_compl J y
    have hne' := hsub _ hc
    intro hz
    apply hne'
    linear_combination hcomp - hz
  · rw [if_neg h0, zero_add]
    obtain ⟨i, hi⟩ := hI
    have mul_vec_mem_kernel : i ≠ 0 := fun h => h0 (h ▸ hi)
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 mul_vec_mem_kernel
    exact hsub J ⟨l, by simp [blo_104, hi]⟩

end w_arith.Roth_1.Subspace_1
