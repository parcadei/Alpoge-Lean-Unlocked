module

public import P.ExistsRescaledParameterBounds_M33708

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.ContinuousFiniteFamilies
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Group G] [MulAction G I]

theorem based_comparison_label {W Y M : Type} [Fintype W] [DecidableEq W] [Fintype Y] [Fintype M] [DecidableEq M]
    (S : (W → Y) → ℚ) (j : (W → Y) → M) (q : W) :
    BasedComparisonFamily S fun z : W → Y × M =>
      if j (fun v => (z v).1) = (z q).2 then S fun v => (z v).1 else 0 := by
  have h := BasedComparisonFamily.integral_comparison_linear_combination (X := fun _ : W => Y) q (fun _ (_ : M) => (1 : ℚ))
    fun m x => if j x = m then S x else 0
  simp only [one_mul, sum_ite_eq, mem_univ, ite_true] at h
  exact h

theorem product_erase_eq_indicator {W M : Type} [Fintype W] [DecidableEq W] [DecidableEq M] {p u : W} (hu : u ≠ p)
    (z : W → M) :
    finite_product_integrality (univ.erase p) z = if ∀ a, a ≠ p → z a = z u then 1 else 0 := by
  simp only [finite_product_integrality, mem_erase, mem_univ, and_true]
  congr 1
  exact propext ⟨fun h a ha => h a ha u hu, fun h a ha b hb => (h a ha).trans (h b hb).symm⟩

variable (F : MonotoneTensorFunctional P) (w : J → G) (T : (V → X) → ℚ) (u : V) (c : X → I) (y : V → P) (q p : P)

theorem section_erase_range (o : Option (Option V)) {b : P}
    (h : (Set.range fun v : (univ.erase o : Finset _) => extend_by_two_points q p y v) = Set.range (prepend_point b y)) :
    F.val (is_term_eval_section (exists_bounded_integer_kernel_generators (exists_rescaled_parameter_bounds T u c) (finite_product_integrality (A := J) (univ.erase o))) (extend_by_two_points q p y)) ≤
      F.val (is_term_eval_section (exists_rescaled_parameter_bounds T u c) (extend_by_two_points q p y)) + F.g (prepend_point b y) * Real.log (Fintype.card J) := by
  exact (F.mat_101 _ _ _).trans (by rw [F.eval_section_val, F.value_eq_of_range_eq h])

theorem extension_log_bound_right :
    F.val (is_term_eval_section (semilinear_degree_transfer w T u c) (extend_by_two_points q p y)) ≤
      F.val (is_term_eval_section (exists_rescaled_parameter_bounds T u c) (extend_by_two_points q p y)) + F.g (prepend_point q y) * Real.log (Fintype.card J) := by
  refine le_trans (F.exists_residue_specialization (based_comparison_label _ (fun z => (z (some (some u))).2) none) _) <| le_trans
    (F.exists_residue_specialization (BasedComparisonFamily.sub' (fun a z => a.elim ((z.1.1.1, (w z.2)⁻¹ • z.1.1.2), z.2) fun _ => z.1) ?_) _)
    (section_erase_range F T u c y q p (some none) ?_)
  · intro z
    simp only [semilinear_degree_transfer, exists_rescaled_parameter_bounds, exists_bounded_integer_kernel_generators, product_erase_eq_indicator (u := some (some u)) (p := some none) (by simp),
      Option.forall, Option.elim, eq_inv_smul_iff, mul_ite, mul_one, mul_zero, ← ite_and]
    congr 1
    grind
  · ext; simp [Option.exists]

theorem extension_log_bound_left (hG : TranslatedFrame G T u c) :
    F.val (is_term_eval_section (semilinear_degree_transfer w T u c) (extend_by_two_points q p y)) ≤
      F.val (is_term_eval_section (exists_rescaled_parameter_bounds T u c) (extend_by_two_points q p y)) + F.g (prepend_point p y) * Real.log (Fintype.card J) := by
  choose r hr hc using hG
  refine le_trans (F.exists_residue_specialization (based_comparison_label _ (fun z => (z (some (some u))).2) (some none)) _) <| le_trans
    (F.exists_residue_specialization (BasedComparisonFamily.sub' (fun a z => a.elim z.1 fun b => b.elim ((z.1.1.1, w z.2 • z.1.1.2), z.2)
      fun v => ((r (w z.1.2) v z.1.1.1, z.1.1.2), z.1.2)) ?_) _)
    (section_erase_range F T u c y q p none ?_)
  · intro z
    simp only [semilinear_degree_transfer, exists_rescaled_parameter_bounds, exists_bounded_integer_kernel_generators, product_erase_eq_indicator (u := some (some u)) (p := none) (by simp),
      Option.forall, Option.elim, hc, mul_ite, mul_one, mul_zero, ← ite_and]
    split_ifs with h1 h2 h2
    · exact (hr (w (z (some (some u))).1.2) _).symm.trans
        (congrArg T (funext fun v => by rw [h1.2.1 v]))
    all_goals grind [smul_left_cancel_iff]
  · ext; simp [Option.exists]

end Ari_102.FiniteConfigurations.ContinuousFiniteFamilies
