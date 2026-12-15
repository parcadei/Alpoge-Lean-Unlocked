module

public import P.ExistsUniformTraceBound_M17797

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable {Γ Δ Θ : Type}

theorem finite_projection_uniformization (I : Finset prime_measure_index) : siegel_uniformization_1 (fin_110 I) := by
  refine ⟨FiniteMeasureModels.loc_finite_coordinate_projection I, fun c => ?_⟩
  rw [← FiniteMeasureModels.configuration_singleton_measure I c, map_measureReal_apply (FiniteMeasureModels.measurable_finite_coordinate_projection I) MeasurableSet.of_discrete]
  rfl

theorem siegel_uniformization_1.prime_power_lift_condition_reindex [Fintype Γ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (g : residue_coordinate_space) : siegel_uniformization_1 (prime_power_lift_condition_reindex g E) :=
  ⟨h.1.prime_power_lift_condition_reindex g, fun c => (frame_matrix_reindex_eq g (h.1.comp (· = c))).trans (h.2 c)⟩

theorem siegel_uniformization_1.comp [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) {f : Γ → Δ} (hf : padic_coefficient_condition f) :
    siegel_uniformization_1 (f ∘ E) := by
  classical
  refine ⟨h.1.comp f, fun c => (FiniteMeasureModels.uniform_event_pullback_eq h (f · = c)).trans ?_⟩
  have hΓ : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E 0⟩).ne'
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne'
  rw [complex_function_condition_2.thi_100, div_eq_div_iff hΓ hΔ, one_mul, ← hf c, Nat.cast_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem uniform_fibers_of_equiv [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : padic_coefficient_condition e := fun c => by
  have : Unique {a // e a = c} :=
    ⟨⟨⟨e.symm c, e.apply_symm_apply c⟩⟩, fun a => Subtype.ext (e.eq_symm_apply.2 a.2)⟩
  rw [Nat.card_unique, one_mul, Fintype.card_congr e]

theorem prime_condition_of_surjective [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
    (hf : Function.Surjective f) : padic_coefficient_condition f := fun c => by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun c' _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf c') (hf c),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

namespace FiniteMeasureModels
theorem siegel_uniformization_comp_equiv [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (e : Γ ≃ Δ) : siegel_uniformization_1 fun ω => e (E ω) :=
  h.comp (uniform_fibers_of_equiv e)

theorem independent_expectation_mul {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
    thi_100 (fun ω => P (Z ω) ∧ Q (Z' ω)) = thi_100 (fun ω => P (Z ω)) * thi_100 fun ω => Q (Z' ω) := by
  classical
  obtain ⟨s, hs⟩ := analytic_interpolation_of_height_bound h.1
  obtain ⟨t, ht⟩ := analytic_interpolation_of_height_bound h.2.1
  rw [frame_predicate_rename (h.1.exi_114 h.2.1) (fun x => P x.1 ∧ Q x.2) (s := s ×ˢ t) fun ω => Finset.mem_product.2 ⟨hs ω, ht ω⟩,
    frame_predicate_rename h.1 P hs, frame_predicate_rename h.2.1 Q ht, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.filter_product]
  refine Finset.sum_congr (by congr) fun x _ => ?_
  rw [← h.2.2]
  exact frame_matrix_congr fun ω => Prod.ext_iff

theorem random_variable_relation_refl (Z : characteristic_locus → Γ) : observable_relation Z Z := fun _ _ e => e
theorem observable_relation_prime_power_zero_one (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z (exi_114 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem coordinate_pair_relation (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z' (exi_114 Z Z') := fun _ _ e => congrArg Prod.snd e

theorem siegel_uniformization_fst_of_prod_1 [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 E E')) : siegel_uniformization_1 E := by
  refine ⟨h.1.smooth_curve_pair_function (observable_relation_prime_power_zero_one E E'), fun c => ?_⟩
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E' 0⟩).ne'
  rw [← sum_fiber_measure_eq (h.1.smooth_curve_pair_function (coordinate_pair_relation E E')) (A := fun ω => E ω = c) (h.1.comp (·.1 = c)) (s := Finset.univ)
    fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun z _ => (frame_matrix_congr fun ω => and_comm.trans Prod.ext_iff.symm).trans (h.2 (c, z)),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, mul_one_div,
    div_mul_cancel_right₀ hΔ, one_div]

theorem uniformization_right [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 E E')) : siegel_uniformization_1 E' :=
  siegel_uniformization_fst_of_prod_1 (siegel_uniformization_comp_equiv h (Equiv.prodComm Γ Δ))
end FiniteMeasureModels

theorem uniform_pair_iff [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} :
    siegel_uniformization_1 (exi_114 E E') ↔ siegel_uniformization_1 E ∧ siegel_uniformization_1 E' ∧ Indep E E' := by
  have card : (1 : ℝ) / Fintype.card (Γ × Δ) = 1 / Fintype.card Γ * (1 / Fintype.card Δ) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  constructor
  · intro h
    have h₁ := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h
    have h₂ := FiniteMeasureModels.uniformization_right h
    refine ⟨h₁, h₂, h₁.1, h₂.1, fun c z => ?_⟩
    rw [h₁.2, h₂.2, ← card, ← h.2 (c, z)]
    exact FiniteMeasureModels.frame_matrix_congr fun ω => (Prod.mk_inj).symm
  · rintro ⟨h₁, h₂, h⟩
    refine ⟨h₁.1.exi_114 h₂.1, fun c => ?_⟩
    rw [card, ← h₁.2 c.1, ← h₂.2 c.2, ← h.2.2]
    exact FiniteMeasureModels.frame_matrix_congr fun ω => Prod.ext_iff

theorem joint_iff_marginals_and_independence {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {E : ∀ α, characteristic_locus → Γ α} : siegel_uniformization_1 (fun ω α => E α ω) ↔ (∀ α, siegel_uniformization_1 (E α)) ∧ joint_observable_condition E := by
  have card : (1 : ℝ) / Fintype.card (∀ α, Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by simp
  constructor
  · intro h
    have h₁ : ∀ α, siegel_uniformization_1 (E α) := fun α => FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.piSplitAt α Γ))
    refine ⟨h₁, fun α => (h₁ α).1, fun c => ?_⟩
    rw [Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← card, ← h.2 c]
    exact FiniteMeasureModels.frame_matrix_congr fun ω => funext_iff.symm
  · rintro ⟨h₁, h⟩
    refine ⟨Loc.wei_100 h.1, fun c => ?_⟩
    rw [card, ← Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← h.2]
    exact FiniteMeasureModels.frame_matrix_congr fun ω => funext_iff

theorem Indep.symm {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') : Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c => by rw [mul_comm, ← h.2.2]; exact FiniteMeasureModels.frame_matrix_congr fun ω => and_comm⟩

theorem Indep.prime_power_lift_condition_reindex {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') (g : residue_coordinate_space) : Indep (prime_power_lift_condition_reindex g Z) (prime_power_lift_condition_reindex g Z') := by
  refine ⟨h.1.prime_power_lift_condition_reindex g, h.2.1.prime_power_lift_condition_reindex g, fun c z => ?_⟩
  have e := frame_matrix_reindex_eq g ((h.1.exi_114 h.2.1).comp fun x => x.1 = c ∧ x.2 = z)
  have e₁ := frame_matrix_reindex_eq g (h.1.comp (· = c))
  have e₂ := frame_matrix_reindex_eq g (h.2.1.comp (· = z))
  exact e.trans ((h.2.2 c z).trans (congrArg₂ (· * ·) e₁ e₂).symm)

theorem Indep.mono {Γ' Δ' : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {Y : characteristic_locus → Γ'} {Y' : characteristic_locus → Δ'} (h : Indep Z Z')
    (hY : observable_relation Y Z) (hY' : observable_relation Y' Z') : Indep Y Y' := by
  refine ⟨h.1.smooth_curve_pair_function hY, h.2.1.smooth_curve_pair_function hY', fun c z => ?_⟩
  obtain ⟨P, hP⟩ := FiniteMeasureModels.exists_predicate_of_observable (Z := Z) (A := fun ω => Y ω = c) fun ω ω' e => congrArg (· = c) (hY ω ω' e)
  obtain ⟨Q, hQ⟩ := FiniteMeasureModels.exists_predicate_of_observable (Z := Z') (A := fun ω => Y' ω = z) fun ω ω' e => congrArg (· = z) (hY' ω ω' e)
  rw [hP, hQ, ← FiniteMeasureModels.independent_expectation_mul h]
  exact FiniteMeasureModels.frame_matrix_congr fun ω => by rw [congrFun hP ω, congrFun hQ ω]

theorem indep_of_disjoint_supports {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {I I' : Finset prime_measure_index} (h : DependsOn Z (I : Set prime_measure_index))
    (h' : DependsOn Z' (I' : Set prime_measure_index)) (hd : Disjoint I I') : Indep Z Z' :=
  ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => FiniteMeasureModels.independent_intersection_product (FiniteMeasureModels.depends_on_of_observable h (FiniteMeasureModels.observable_relation_comp_1 Z (· = c)))
    (FiniteMeasureModels.depends_on_of_observable h' (FiniteMeasureModels.observable_relation_comp_1 Z' (· = z))) hd⟩

theorem Indep.indep_pair_reassoc {Z₁ : characteristic_locus → Γ} {Z₂ : characteristic_locus → Δ} {Z₃ : characteristic_locus → Θ} (h : Indep Z₁ (exi_114 Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
    Indep (exi_114 Z₁ Z₂) Z₃ ∧ Indep Z₂ (exi_114 Z₁ Z₃) := by
  have all : ∀ a b c, thi_100 (fun ω => Z₁ ω = a ∧ exi_114 Z₂ Z₃ ω = (b, c)) =
      thi_100 (fun ω => Z₁ ω = a) * (thi_100 (fun ω => Z₂ ω = b) * thi_100 fun ω => Z₃ ω = c) := fun a b c => by
    rw [h.2.2, ← h'.2.2]
    exact congrArg _ (FiniteMeasureModels.frame_matrix_congr fun ω => Prod.ext_iff)
  have h₂ := h.mono (FiniteMeasureModels.random_variable_relation_refl Z₁) (FiniteMeasureModels.observable_relation_prime_power_zero_one Z₂ Z₃)
  have h₃ := h.mono (FiniteMeasureModels.random_variable_relation_refl Z₁) (FiniteMeasureModels.coordinate_pair_relation Z₂ Z₃)
  refine ⟨⟨h.1.exi_114 h'.1, h'.2.1, fun ⟨a, b⟩ c => ?_⟩, h'.1, h.1.exi_114 h'.2.1, fun b ⟨a, c⟩ => ?_⟩
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₂.2.2, mul_assoc, ← all]
    exact FiniteMeasureModels.frame_matrix_congr fun ω => and_assoc
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₃.2.2, mul_left_comm, ← all]
    exact FiniteMeasureModels.frame_matrix_congr fun ω => and_left_comm

theorem Indep.finite_polynomial_system_estimate [Fintype Γ] {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
    siegel_uniformization_1 (fun ω => e (Z ω) (E ω)) ∧ Indep (fun ω => e (Z ω) (E ω)) Z := by
  have loc : Loc fun ω => e (Z ω) (E ω) := (h.1.exi_114 h.2.1).comp fun x => e x.2 x.1
  have mem_and_valuation_lt_one_of_specialization : ∀ c z, thi_100 (fun ω => e (Z ω) (E ω) = c ∧ Z ω = z) = 1 / Fintype.card Γ * thi_100 fun ω => Z ω = z := by
    intro c z
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    exact FiniteMeasureModels.frame_matrix_congr fun ω => and_congr_left fun hz => by rw [hz, Equiv.eq_symm_apply]
  have eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 fun ω => e (Z ω) (E ω) := by
    refine ⟨loc, fun c => ?_⟩
    obtain ⟨s, hs⟩ := FiniteMeasureModels.analytic_interpolation_of_height_bound h.2.1
    rw [← FiniteMeasureModels.sum_fiber_measure_eq h.2.1 (A := fun ω => e (Z ω) (E ω) = c) (loc.comp (· = c)) fun ω _ => hs ω,
      Finset.sum_congr rfl fun z _ => (FiniteMeasureModels.frame_matrix_congr fun ω => and_comm).trans (mem_and_valuation_lt_one_of_specialization c z),
      ← Finset.mul_sum, FiniteMeasureModels.sum_fiber_measures_eq_one h.2.1 hs, mul_one]
  exact ⟨eventually_norm_sub_fderiv_le_second_variable, loc, h.2.1, fun c z => by rw [mem_and_valuation_lt_one_of_specialization, eventually_norm_sub_fderiv_le_second_variable.2]⟩

namespace FiniteMeasureModels
theorem independent_of_disjoint_dependencies {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} {I : σ → Finset prime_measure_index}
    (h : ∀ α, DependsOn (Z α) (I α : Set prime_measure_index)) (hd : Pairwise fun α β => Disjoint (I α) (I β)) : joint_observable_condition Z := by
  classical
  refine ⟨fun α => ⟨I α, h α⟩, fun c => ?_⟩
  have key : ∀ s : Finset σ, thi_100 (fun ω => ∀ α ∈ s, Z α ω = c α) = ∏ α ∈ s, thi_100 fun ω => Z α ω = c α := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using probability_eq_one_of_forall fun _ => trivial
    | insert α s hα ih =>
      have dep : DependsOn (fun ω => ∀ β ∈ s, Z β ω = c β) ((s.biUnion I : Finset prime_measure_index) : Set prime_measure_index) :=
        fun ω ω' e => propext (forall₂_congr fun β hβ => by
          rw [h β fun n hn => e n (Finset.mem_biUnion.2 ⟨β, hβ, hn⟩)])
      rw [Finset.prod_insert hα, ← ih, ← independent_intersection_product (depends_on_of_observable (h α) (observable_relation_comp_1 _ (· = c α))) dep
        ((Finset.disjoint_biUnion_right ..).2 fun β hβ => hd fun e => hα (e ▸ hβ))]
      exact frame_matrix_congr fun ω => Finset.forall_mem_insert ..
  simpa using key Finset.univ

theorem residue_compatible_of_local {Z : characteristic_locus → Γ} (h : Loc Z) (g : residue_coordinate_space) : residue_families_compatible (prime_power_lift_condition_reindex g Z) Z := fun c => frame_matrix_reindex_eq g (h.comp (· = c))

theorem uniformizations_equivalent [Fintype Γ] {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (h' : siegel_uniformization_1 E') : residue_families_compatible E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm

theorem joint_law_eq_of_uniform_indep {Z Y : characteristic_locus → Γ} {Z' Y' : characteristic_locus → Δ} (h : Indep Z Z') (h' : Indep Y Y') (l : residue_families_compatible Z Y)
    (l' : residue_families_compatible Z' Y') : residue_families_compatible (exi_114 Z Z') (exi_114 Y Y') := fun ⟨c, z⟩ => by
  simp only [Prod.mk.injEq]
  rw [h.2.2, h'.2.2, l, l']
end FiniteMeasureModels

end Ari_102.PrimeLocalAnalysis
