import P.ReducedPeriodMatrix_M04187
import P.ResidueCongrMul_M48751

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)
open w_arith.V.EffectiveForm_1 (Tangent_1 polynomial_coordinate_family_condition)
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open Fintype (card)

namespace integral_generator_condition

section h_arg_6098

theorem projective_condition_zero {α : Type} {X b : ℕ} : projective_point_field_condition X b (0 : MvPolynomial α ℤ) :=
  ⟨by simp, by simp [coefficient_height]⟩

theorem mul_108 {α β : Type} {f : α → β} (hf : Function.Injective f) {X b : ℕ} {P : MvPolynomial α ℤ}
    (h : projective_point_field_condition X b P) : projective_point_field_condition X b (rename f P) := by
  classical
  have hn : coefficient_height (rename f P) = coefficient_height P := by
    unfold coefficient_height
    rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
    simp [coeff_rename_mapDomain f hf]
  exact ⟨(totalDegree_rename_le f P).trans h.1, hn.trans_le h.2⟩

theorem subst_rename_inr {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial ι ℤ) :
    subst p (rename Sum.inr Q) = map (algebraMap ℤ F) Q := by
  unfold subst
  rw [aeval_rename, Sum.elim_comp_inr]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q k hq => simp only [map_mul, hq, aeval_X, map_X]

theorem sum_mul_pderiv_rename {α β F : Type} [Fintype α] [Fintype β] [DecidableEq β] [CommRing F] {f : α → β}
    (hf : Function.Injective f) (u x : β → F) (P : MvPolynomial α ℤ) :
    ∑ l, u l * aeval x (pderiv l (rename f P)) = ∑ o, u (f o) * aeval (x ∘ f) (pderiv o P) := by
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun o => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro hl'
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 (vars_rename f P hl')
    exact hl ⟨o, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]

theorem derivation_mv_polynomial_aeval {ι K : Type} [Fintype ι] [Field K] [CharZero K] (d : Derivation ℚ K K) (y : ι → K)
    (Q : MvPolynomial ι ℤ) : d (aeval y Q) = ∑ l, aeval y (pderiv l Q) * d (y l) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hx : ∀ l, aeval y (pderiv l (p * X i)) = (if i = l then aeval y p else 0) + y i * aeval y (pderiv l p) := by
      intro l
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs with h <;> simp [smul_eq_mul]
    simp only [hx, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring

end h_arg_6098

section System
variable {σ : Type} {s r : ℕ} (e : Fin s ↪ σ)

def exists_chart_for_parameter_fiber (i : σ) (o : Option (Fin s)) : σ ⊕ Fin r := .inl (o.elim i e)

theorem parameter_fiber_chart (i : σ) : exists_chart_for_parameter_fiber (r := r) e i none = .inl i := rfl

theorem parameter_fiber_chart_at_index (i : σ) (j : Fin s) : exists_chart_for_parameter_fiber (r := r) e i (some j) = .inl (e j) := rfl

theorem injective_of_not_mem_range {i : σ} (hi : i ∉ Set.range e) : Function.Injective (exists_chart_for_parameter_fiber (r := r) e i) := by
  rintro (_ | j) (_ | j') h <;> simp only [exists_chart_for_parameter_fiber, Option.elim, Sum.inl.injEq] at h
  · rfl
  · exact absurd ⟨j', h.symm⟩ hi
  · exact absurd ⟨j, h⟩ hi
  · rw [e.injective h]

def exists_embedding_transcendental_image : Finset (σ ⊕ Fin r) := Finset.univ.map (e.trans (Function.Embedding.inl))

theorem inl_mem_image_iff_mem_range {i : σ} : (.inl i : σ ⊕ Fin r) ∈ exists_embedding_transcendental_image e ↔ i ∈ Set.range e := by
  simp [exists_embedding_transcendental_image]

theorem right_index_not_mem (k : Fin r) : (.inr k : σ ⊕ Fin r) ∉ exists_embedding_transcendental_image e := by
  simp [exists_embedding_transcendental_image]

def sum_complement_equiv : Fin s ≃ exists_embedding_transcendental_image (r := r) e :=
  Equiv.ofBijective (fun i => ⟨.inl (e i), (inl_mem_image_iff_mem_range e).2 ⟨i, rfl⟩⟩)
    ⟨fun i i' h => e.injective (Sum.inl_injective (congrArg Subtype.val h)), fun ⟨l, hl⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
      exact ⟨i, rfl⟩⟩

open Classical in
def presentation_relation (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) :
    σ ⊕ Fin r → MvPolynomial (σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => if i ∈ Set.range e then 0 else rename (exists_chart_for_parameter_fiber e i) (P i)) ρ

theorem presentation_relation_inl (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) {i : σ}
    (hi : i ∉ Set.range e) : presentation_relation e ρ P (.inl i) = rename (exists_chart_for_parameter_fiber e i) (P i) := by
  simp [presentation_relation, hi]

theorem presentation_relation_inr (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (k : Fin r) :
    presentation_relation e ρ P (.inr k) = ρ k := rfl

theorem presentation_relation_field_condition {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {P : σ → MvPolynomial (Option (Fin s)) ℤ} {X b : ℕ}
    (hρ : ∀ k, projective_point_field_condition X b (ρ k)) (hP : ∀ i ∉ Set.range e, projective_point_field_condition X b (P i)) (l : σ ⊕ Fin r) :
    projective_point_field_condition X b (presentation_relation e ρ P l) := by
  classical
  rcases l with i | k
  · by_cases hi : i ∈ Set.range e
    · simp only [presentation_relation, Sum.elim_inl, hi, if_true]
      exact projective_condition_zero
    · rw [presentation_relation_inl e ρ P hi]
      exact mul_108 (injective_of_not_mem_range e hi) (hP i hi)
  · exact hρ k

end System

section Tangent
variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {s r : ℕ} {e : Fin s ↪ σ}
  {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {P : σ → MvPolynomial (Option (Fin s)) ℤ} {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F}

theorem tangent_eq_zero_of_etale (hT : Tangent_1 ρ x V)
    (hP : ∀ i ∉ Set.range e, aeval (x ∘ exists_chart_for_parameter_fiber e i) (pderiv none (P i)) ≠ 0) (u : σ ⊕ Fin r → F)
    (he : ∀ j, u (.inl (e j)) = 0)
    (hu : ∀ i ∉ Set.range e, ∑ o, u (exists_chart_for_parameter_fiber e i o) * aeval (x ∘ exists_chart_for_parameter_fiber e i) (pderiv o (P i)) = 0)
    (hρ : ∀ k, ∑ l, u l * aeval x (pderiv l (ρ k)) = 0) : u = 0 := by
  have hl : ∀ i, u (.inl i) = 0 := by
    intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      exact he j
    · have h := hu i hi
      rw [Fintype.sum_option] at h
      simp only [parameter_fiber_chart, parameter_fiber_chart_at_index, he, zero_mul, Finset.sum_const_zero, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_right (hP i hi)
  have hr : (fun k => u (.inr k)) = 0 := by
    have hM : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 := hT.2.1
    refine Matrix.eq_zero_of_mulVec_eq_zero hM (funext fun k => ?_)
    have h := hρ k
    rw [Fintype.sum_sum_type] at h
    simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  funext l
  rcases l with l | l
  · exact hl l
  · exact congrFun hr l

theorem polynomial_system_of_nonzero_partials (hT : Tangent_1 ρ x V)
    (hP : ∀ i ∉ Set.range e, aeval (x ∘ exists_chart_for_parameter_fiber e i) (P i) = 0 ∧ aeval (x ∘ exists_chart_for_parameter_fiber e i) (pderiv none (P i)) ≠ 0) :
    polynomial_coordinate_family_condition (exists_embedding_transcendental_image e) (fun l => map (algebraMap ℤ F) (presentation_relation e ρ P l)) x := by
  refine ⟨?_, fun v height_cons_one_le_sum wed_100 => tangent_eq_zero_of_etale hT (fun i hi => (hP i hi).2) v
    (fun j => height_cons_one_le_sum _ ((inl_mem_image_iff_mem_range e).2 ⟨j, rfl⟩)) (fun i hi => ?_) (fun k => ?_)⟩
  · rintro (i | k) hl
    · have hi : i ∉ Set.range e := fun h => hl ((inl_mem_image_iff_mem_range e).2 h)
      rw [aeval_map_algebraMap, presentation_relation_inl e ρ P hi, aeval_rename]
      exact (hP i hi).1
    · rw [aeval_map_algebraMap, presentation_relation_inr]
      exact hT.1 k
  · have h := wed_100 (.inl i) fun h => hi ((inl_mem_image_iff_mem_range e).1 h)
    simp only [pderiv_map, aeval_map_algebraMap, presentation_relation_inl e ρ P hi] at h
    rwa [sum_mul_pderiv_rename (injective_of_not_mem_range e hi)] at h
  · have h := wed_100 (.inr k) (right_index_not_mem e k)
    simpa only [pderiv_map, aeval_map_algebraMap, presentation_relation_inr] using h

theorem tangent_combination_annihilates_jacobian (hT : Tangent_1 ρ x V) (b : σ → F) (k : Fin r) :
    ∑ l, (∑ t, b t * V t l) * aeval x (pderiv l (ρ k)) = 0 := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hT.2.2.2, mul_zero, Finset.sum_const_zero]

end Tangent

theorem arithmetic_scale_reduction {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ} (h : 𝒢.ArithmeticScaleConditions a X L 3) :
    𝒢.ArithmeticScaleConditions a X (L + submodule_dimension_bound_of_span a 1) 2 := by
  have h1 : submodule_dimension_bound_of_span a 1 ≤ submodule_dimension_bound_of_span a 2 := genus_bound_mono a (by norm_num)
  have h2 : 2 * submodule_dimension_bound_of_span a 2 ≤ submodule_dimension_bound_of_span a 3 := twice_genus_bound_le_succ a 2
  refine ⟨h.1, h.2.1.trans (Nat.le_add_right _ _), h.2.2.1, fun H hH hs => h.2.2.2 H hH ?_⟩
  exact projective_point_field_condition_mono_1 (by have := h.2.2.1; omega) le_rfl (polynomial_size_bounds_mono_2 (by omega)) hs

end integral_generator_condition

open integral_generator_condition in
theorem integral_generator_exists : integral_generator_condition := by
  intro hreg ring_hom_ext_of_surjective_mod h_loc_11385 F σ _ _ _ _ a X L r s e ρ P x V A hσ h_ne_zero_72 hX hx hρ hT h_loc_752 hA1 hP
  have hP' : ∀ i ∉ Set.range e, projective_point_field_condition X (size L) (P i) ∧ aeval (x ∘ exists_chart_for_parameter_fiber e i) (P i) = 0 ∧
      aeval (x ∘ exists_chart_for_parameter_fiber e i) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ exists_chart_for_parameter_fiber e i) (pderiv o (P i)) * A k (exists_chart_for_parameter_fiber e i o) = 0 := hP
  obtain ⟨h_loc_21800, hs₀, -⟩ := ring_hom_ext_of_surjective_mod.2
  haveI : IsEmpty (Fin h_loc_21800.s) := by rw [hs₀]; infer_instance
  have hcard : card (σ ⊕ Fin r) ≤ a := by simpa [Fintype.card_sum] using hσ
  obtain ⟨𝒢, ε, ξ, e', hξ, -, hT', house_zero_2⟩ := h_loc_11385 ℚ F h_loc_21800 a X L Empty (σ ⊕ Fin r) Empty.elim (exists_embedding_transcendental_image e)
    (fun l => rename Sum.inr (presentation_relation e ρ P l)) x (by omega) h_ne_zero_72 hX
    (by simpa using le_two_pow_of_le hcard) (fun k => k.elim)
    (fun l => mul_108 Sum.inr_injective (presentation_relation_field_condition e hρ (fun i hi => (hP' i hi).1) l))
    (by
      simp only [subst_rename_inr]
      exact polynomial_system_of_nonzero_partials hT fun i hi => ⟨(hP' i hi).2.1, (hP' i hi).2.2.1⟩)
  have h_loc_3506 : ∀ i ∉ Set.range e, aeval (ξ ∘ exists_chart_for_parameter_fiber e i) (P i) = 0 := fun i hi => by
    have h := house_zero_2 (.inl i) fun h => hi ((inl_mem_image_iff_mem_range e).1 h)
    rwa [aeval_rename, Sum.elim_comp_inr, presentation_relation_inl e ρ P hi, aeval_rename] at h
  have hzρ : ∀ k, aeval ξ (ρ k) = 0 := fun k => by
    have h := house_zero_2 (.inr k) (right_index_not_mem e k)
    rwa [aeval_rename, Sum.elim_comp_inr, presentation_relation_inr] at h
  let j : Fin s ≃ Fin 𝒢.s := (sum_complement_equiv e).trans ((Equiv.emptySum (Fin h_loc_21800.s) _).symm.trans e')
  have hj : ∀ i, 𝒢.T (j i) = ξ (.inl (e i)) := fun i => hT' (sum_complement_equiv e i)
  refine ⟨𝒢, j, ξ, ⟨hcard, fun l => ⟨(hξ l).1, by rw [(hξ l).2]; exact hx l⟩⟩, funext fun l => (hξ l).2,
    funext fun i => (hj i).symm, hzρ, fun h_le_2285 i => ?_⟩
  have hR := hreg F 𝒢 a X (L + submodule_dimension_bound_of_span a 1)
  have h_loc_20176 : ∀ l, 𝒢.D (j i) (ξ l) ∈ 𝒢.z.A := fun l =>
    (hR.2.2.2.2.2.1 (ξ l) (𝒢.D (j i)) (arithmetic_scale_reduction 𝒢 h_le_2285) (hξ l).1 fun i' => (hR.2.1 hX).1.2 (j i) i').1
  have hmem : ∀ l, ξ l ∈ 𝒢.z.A := fun l => (hξ l).1.1
  have hdiff : ∀ {ι : Type} [Fintype ι] (f : ι → σ ⊕ Fin r) (Q : MvPolynomial ι ℤ), aeval (ξ ∘ f) Q = 0 →
      ∑ o, 𝒢.z.val (𝒢.D (j i) (ξ (f o))) * aeval (x ∘ f) (pderiv o Q) = 0 := by
    intro ι _ f Q hQ
    have hy : ∀ o, (ξ ∘ f) o ∈ 𝒢.z.A := fun o => hmem (f o)
    have hxf : 𝒢.z.val ∘ (ξ ∘ f) = x ∘ f := funext fun o => (hξ (f o)).2
    have h_loc_5629 : ∀ o, aeval (ξ ∘ f) (pderiv o Q) * 𝒢.D (j i) ((ξ ∘ f) o) ∈ 𝒢.z.A := fun o =>
      𝒢.z.A.mul_mem (place_aeval 𝒢.z _ hy _).1 (h_loc_20176 (f o))
    have h0 : 𝒢.z.val (𝒢.D (j i) (aeval (ξ ∘ f) Q)) = 0 := by rw [hQ, map_zero, place_val_zero]
    rw [derivation_mv_polynomial_aeval, (place_val_linear_combination 𝒢.z Finset.univ _ fun o _ => h_loc_5629 o).2] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [residue_congr_mul 𝒢.z (place_aeval 𝒢.z _ hy _).1 (show 𝒢.D (j i) ((ξ ∘ f) o) ∈ 𝒢.z.A from h_loc_20176 (f o)),
      (place_aeval 𝒢.z _ hy _).2, hxf, mul_comm]
    rfl
  have height_bihomogeneous_le : ∀ l, A i l = ∑ t, A i (.inl t) * V t l := fun l => by
    simpa [Matrix.mul_apply] using congrFun (congrFun h_loc_752 i) l
  have hu := tangent_eq_zero_of_etale hT (fun i' hi => (hP' i' hi).2.2.1)
    (fun l => 𝒢.z.val (𝒢.D (j i) (ξ l)) - A i l) (fun j' => ?_) (fun i' hi => ?_) (fun k => ?_)
  · funext l
    exact sub_eq_zero.1 (congrFun hu l)
  · rw [← hj, 𝒢.dual, show A i (.inl (e j')) = (1 : Matrix (Fin s) (Fin s) F) i j' from congrFun (congrFun hA1 i) j']
    by_cases h : i = j'
    · subst h
      simp [val_100]
    · simp [h, place_val_zero]
  · simp only [sub_mul, Finset.sum_sub_distrib, hdiff (exists_chart_for_parameter_fiber e i') (P i') (h_loc_3506 i' hi), zero_sub, neg_eq_zero]
    exact (Finset.sum_congr rfl fun o _ => mul_comm _ _).trans ((hP' i' hi).2.2.2 i)
  · have hA : ∑ l, A i l * aeval x (pderiv l (ρ k)) = 0 :=
      (Finset.sum_congr rfl fun l _ => by rw [height_bihomogeneous_le l]).trans (tangent_combination_annihilates_jacobian hT _ k)
    simp only [sub_mul, Finset.sum_sub_distrib, hA, sub_zero]
    exact hdiff id (ρ k) (hzρ k)

end w_arith.V.number_field_polynomial_2
