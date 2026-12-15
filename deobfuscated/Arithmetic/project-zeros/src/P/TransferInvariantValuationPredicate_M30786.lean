module

public import P.FiniteIndexData_M91999

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.FiniteMatrixWeights
open DenseRationalPlaceSystem

variable {A : DenseRationalPlaceSystem}

def DisjointConjugateSupports (u : OrderedFamilyIso A) (h : ℝ) : Prop :=
  ∃ (μ : Type) (_ : Fintype μ) (U : μ → A.M.Sub Unit) (hU : ∀ j, U j ∈ A.arithmetic_bounds_of_common_scale),
    exists_multiple_of_eigenvalue_mem (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) (generated_sublattice_product fun j => generated_sublattice_of_mem (hU j)) = u ∧
      ∑ j, Real.binEntropy (Fin_101.eta_100 (U j)) = h

theorem DisjointConjugateSupports.exists_bounded_local_ideal_expansion : DisjointConjugateSupports (0 : OrderedFamilyIso A) 0 :=
  ⟨Empty, inferInstance, Empty.elim, (·.elim), generated_element_eq_zero_of_empty _, by simp⟩

theorem DisjointConjugateSupports.con_101 {U : A.M.Sub Unit} (hU : U ∈ A.arithmetic_bounds_of_common_scale) :
    DisjointConjugateSupports (exists_multiple_of_eigenvalue_mem U (generated_sublattice_of_mem hU)) (Real.binEntropy (Fin_101.eta_100 U)) :=
  ⟨Unit, inferInstance, fun _ => U, fun _ => hU,
    cls_eq_of_eventually_eq (int_102.Sub.ext fun _ => by rw [weighted_atlas_transform.mem_coordinate_product_iff, Unique.forall_iff]) _ _, by simp⟩

theorem DisjointConjugateSupports.add {u u' : OrderedFamilyIso A} {h h' : ℝ} (hu : DisjointConjugateSupports u h) (hu' : DisjointConjugateSupports u' h') :
    DisjointConjugateSupports (u + u') (h + h') := by
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  obtain ⟨μ', _, U', hU', rfl, rfl⟩ := hu'
  exact ⟨μ ⊕ μ', inferInstance, Sum.elim U U', Sum.forall.2 ⟨hU, hU'⟩,
    cls_eq_of_eventually_eq (FiniteMatrixWeights.weighted_transform_derivative_congr U U') _ _, Fintype.sum_sum_type _⟩

theorem DisjointConjugateSupports.local_data_add_nsmul {u : OrderedFamilyIso A} {h : ℝ} (hu : DisjointConjugateSupports u h) (n : ℕ) : DisjointConjugateSupports (n • u) (n * h) := by
  induction n with
  | zero => simpa using DisjointConjugateSupports.exists_bounded_local_ideal_expansion
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hu

theorem NumberFieldGenerationBounds.le_of_disjoint_conjugate_supports {a b u t : OrderedFamilyIso A} {v h : ℝ} (pri_108 : NumberFieldGenerationBounds a b v) (hu : DisjointConjugateSupports u h)
    (e : b + u = a + t) : v ≤ h := by
  obtain ⟨p, rfl, rfl, wed_100⟩ := pri_108
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  induction t using OrderedFamilyIso.algebraic_independent_of_adjoin_eq_top with | _ θ T hT
  obtain ⟨f, hf⟩ := image_eq_iff_sub_mem_low.1 e
  have hc := (⟨p.S, p.word, p.g, p.inj, Real.log p.R, fun k i hk => by
    refine Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 hk)) ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast p.bound k i, U, hU, T, f, hf⟩ : GeneratedSublatticeEmbedding A _ _ _ _ _).weighted_lower_bound_nonpos
  simp only [GeneratedSublatticeEmbedding.local_exponent_sum_sub_correction] at hc
  simp only [FiniteIndexData.val] at wed_100
  linarith

theorem nsmul_add_eq_of_add_eq {M : Type*} [AddCommMonoid M] {x y c : M} (e : x + c = y + c)
    (n : ℕ) : n • x + c = n • y + c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, add_right_comm, ih, add_assoc, add_comm c x, e, ← add_assoc]

theorem NumberFieldGenerationBounds.local_quantity_le {a b u t c : OrderedFamilyIso A} {v h : ℝ} (pri_108 : NumberFieldGenerationBounds a b v) (hu : DisjointConjugateSupports u h)
    (e : b + u + c = a + t + c) : v ≤ h := by
  obtain ⟨w, hw⟩ := NumberFieldGenerationBounds.exists_root_reflection_matrix c
  have key (n : ℕ) : n * v + w ≤ n * h := by
    refine ((pri_108.local_data_add_nsmul n).add hw).le_of_disjoint_conjugate_supports (hu.local_data_add_nsmul n) (t := n • t) ?_
    have := nsmul_add_eq_of_add_eq e n
    rw [nsmul_add, nsmul_add] at this
    convert this using 1 <;> abel
  by_contra hlt
  push_neg at hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (-w / (v - h))
  rw [div_lt_iff₀ (sub_pos.2 hlt), mul_sub] at hn
  linarith [key n]

abbrev GradedFractionGenerators (A : DenseRationalPlaceSystem) : Type 1 := Algebra.GrothendieckAddGroup (OrderedFamilyIso A)
abbrev transfer_invariant_valuation_predicate : OrderedFamilyIso A →+ GradedFractionGenerators A := Algebra.GrothendieckAddGroup.of

theorem transfer_eq_iff_add_eq {a b : OrderedFamilyIso A} : transfer_invariant_valuation_predicate a = transfer_invariant_valuation_predicate b ↔ ∃ c, a + c = b + c :=
  (AddLocalization.addMonoidOf ⊤).eq_iff_exists.trans
    ⟨fun ⟨c, h⟩ => ⟨c, by rwa [add_comm, add_comm b]⟩,
      fun ⟨c, h⟩ => ⟨⟨c, AddSubmonoid.mem_top c⟩, by rwa [add_comm, add_comm _ b]⟩⟩

def graded_fraction_bound (x : GradedFractionGenerators A) (γ : ℝ) : Prop :=
  ∃ a b u t v h, NumberFieldGenerationBounds a b v ∧ DisjointConjugateSupports u h ∧ x = transfer_invariant_valuation_predicate b + transfer_invariant_valuation_predicate u - (transfer_invariant_valuation_predicate a + transfer_invariant_valuation_predicate t) ∧ γ ≤ v - h

theorem graded_fraction_bound.exists_bounded_local_ideal_expansion : graded_fraction_bound (0 : GradedFractionGenerators A) 0 :=
  ⟨0, 0, 0, 0, 0, 0, NumberFieldGenerationBounds.exists_bounded_local_ideal_expansion, DisjointConjugateSupports.exists_bounded_local_ideal_expansion, by simp, by simp⟩

theorem graded_fraction_bound.add {x y : GradedFractionGenerators A} {γ δ : ℝ} (hx : graded_fraction_bound x γ) (hy : graded_fraction_bound y δ) :
    graded_fraction_bound (x + y) (γ + δ) := by
  obtain ⟨a, b, u, t, v, h, pri_108, hu, rfl, hγ⟩ := hx
  obtain ⟨a', b', u', t', v', h', h_loc_17811, hu', rfl, hδ⟩ := hy
  exact ⟨a + a', b + b', u + u', t + t', v + v', h + h', pri_108.add h_loc_17811, hu.add hu',
    by simp only [map_add]; abel, by linarith⟩

theorem graded_fraction_bound.local_data_add_nsmul {x : GradedFractionGenerators A} {γ : ℝ} (hx : graded_fraction_bound x γ) (n : ℕ) : graded_fraction_bound (n • x) (n * γ) := by
  induction n with
  | zero => simpa using graded_fraction_bound.exists_bounded_local_ideal_expansion
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hx

theorem graded_fraction_bound.frobenius_descent_of_stable {a b : OrderedFamilyIso A} {v : ℝ} (h : NumberFieldGenerationBounds a b v) : graded_fraction_bound (transfer_invariant_valuation_predicate b - transfer_invariant_valuation_predicate a) v :=
  ⟨a, b, 0, 0, v, 0, h, DisjointConjugateSupports.exists_bounded_local_ideal_expansion, by simp, by simp⟩

theorem graded_fraction_bound.scaled_box_comparison {u : OrderedFamilyIso A} {h : ℝ} (hu : DisjointConjugateSupports u h) : graded_fraction_bound (transfer_invariant_valuation_predicate u) (-h) :=
  ⟨0, 0, u, 0, 0, h, NumberFieldGenerationBounds.exists_bounded_local_ideal_expansion, hu, by simp, by simp⟩

theorem graded_fraction_bound.exi_106 (t : OrderedFamilyIso A) : graded_fraction_bound (-transfer_invariant_valuation_predicate t) 0 :=
  ⟨0, 0, 0, t, 0, 0, NumberFieldGenerationBounds.exists_bounded_local_ideal_expansion, DisjointConjugateSupports.exists_bounded_local_ideal_expansion, by simp, by simp⟩

theorem graded_fraction_bound.nonpos_of_zero_fraction_bound {γ : ℝ} (h : graded_fraction_bound (0 : GradedFractionGenerators A) γ) : γ ≤ 0 := by
  obtain ⟨a, b, u, t, v, h', pri_108, hu, e, hγ⟩ := h
  rw [eq_comm, sub_eq_zero, ← map_add, ← map_add, transfer_eq_iff_add_eq] at e
  obtain ⟨c, hc⟩ := e
  linarith [pri_108.local_quantity_le hu hc]

end Ari_102.FiniteMatrixWeights
