module
public import P.ExistsGeometricBoundOfGenerators_M14854
import P.FgAdjoinAndIsTranscendenceBasis_M56140
import P.TotalDegreePderivLeOfLeSucc_M13932

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace EffectiveForm_1
open w_arith.V.EffectiveForm_1 PolynomialVariables_1

variable {r : ℕ} {B : Finset (Fin (r + 1))}

section AnalyticLocalSection

private lemma marked_index_not_mem_coordinate_fiber (o : Fin (r + 1)) :
    (marked_index_space.exists_aeval_compatible_specialization : marked_index_space r B) ∉ coordinate_fiber o := by
  simp [coordinate_fiber, marked_index_space.exists_aeval_compatible_specialization, marked_index_space.exists_geometric_bound_of_generators]

private lemma mem_coordinate_fiber_iff_ne (o l : Fin (r + 1)) :
    (marked_index_space.exists_geometric_bound_of_generators l : marked_index_space r B) ∈ coordinate_fiber o ↔ l ≠ o := by
  simp [coordinate_fiber, marked_index_space.exists_geometric_bound_of_generators]

private lemma cyclic_index_not_mem_coordinate_fiber (o l : Fin (r + 1)) (b : B) :
    marked_index_space.exists_factor_cyclic_quotient l b ∉ coordinate_fiber o := by
  simp [coordinate_fiber, marked_index_space.exists_factor_cyclic_quotient, marked_index_space.exists_geometric_bound_of_generators]

private lemma shift_not_mem_coordinate_fiber (o l : Fin (r + 1)) (b : B) :
    marked_index_space.shift l b ∉ coordinate_fiber o := by
  simp [coordinate_fiber, marked_index_space.shift, marked_index_space.exists_geometric_bound_of_generators]

private lemma etale_index_not_mem_coordinate_fiber (o : Fin (r + 1)) (b : B) :
    marked_index_space.exists_etale_principal_quotient b ∉ coordinate_fiber o := by
  simp [coordinate_fiber, marked_index_space.exists_etale_principal_quotient, marked_index_space.exists_geometric_bound_of_generators]

end AnalyticLocalSection

theorem specialization_bound_of_polynomial_relation {G : ℕ → ℕ} (hG : Num_100 G) {k : Type} [Field k] [NumberField k]
    {θ : k} {g : ℕ} (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Bounded_1 g μ ∧ aeval (fun _ => θ) μ = 0)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (hq : Bounded_1 g qs) {e : ℕ} (he : e ≤ g)
    (hr : r + 1 ≤ g) {F : Type} [Field F] [NumberField F] [Algebra k F] (ζ : Fin (r + 1) → F)
    (o : Fin (r + 1)) (ho : ζ o = 1) (hB : ∀ b ∈ B, ζ b ≠ 0) :
    ∃ μ' : MvPolynomial Unit ℤ, Bounded_1 (G g) μ' ∧ aeval (fun _ => θ) μ' = 0 ∧
      polynomial_coordinate_family_condition (coordinate_fiber o) (auxiliary_substitution_1 (B := B) μ' qs e o)
        (chart_quotient_relations (algebraMap k F θ) ζ e (aeval ζ (specialise_1 θ qs))) ∧
      (∀ i ∉ coordinate_fiber o, Bounded_1 (G g) (auxiliary_substitution_1 (B := B) μ' qs e o i)) ∧
      Fintype.card (marked_index_space r B) ≤ G g := by
  obtain ⟨μ, hμ0, h_loc_15469, h_arg_11062⟩ := hμ
  obtain ⟨μ', ⟨⟩, h_loc_6980, h0, h1⟩ := h_loc_15469.exists_auxiliary_of_eval_zero hμ0 h_arg_11062 (g' := G g)
    ((by nlinarith : g * (g + 1) ≤ (g + 2) ^ 2).trans
      ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)))
  have hg : 1 ≤ g := by omega
  have h_le_422 : g + 2 ≤ G g := (Nat.le_self_pow (by omega) (g + 2)).trans (hG.2 g)
  set x : marked_index_space r B → F := chart_quotient_relations (algebraMap k F θ) ζ e (aeval ζ (specialise_1 θ qs))
    with hx
  have h_le_4905 : aeval x (rename (fun _ : Unit => (marked_index_space.exists_aeval_compatible_specialization : marked_index_space r B)) μ') = 0 := by
    rw [aeval_rename]
    change aeval (algebraMap k F ∘ fun _ : Unit => θ) μ' = 0
    rw [aeval_algebraMap_apply, h0, map_zero]
  have h_loc_20070 : aeval x (rename (fun _ : Unit => (marked_index_space.exists_aeval_compatible_specialization : marked_index_space r B))
      (pderiv () μ')) ≠ 0 := by
    rw [aeval_rename]
    change aeval (algebraMap k F ∘ fun _ : Unit => θ) (pderiv () μ') ≠ 0
    rw [aeval_algebraMap_apply]
    exact (map_ne_zero _).mpr h1
  have hb : ∀ b : B, ζ b ≠ 0 := fun b => hB b b.2
  refine ⟨μ', h_loc_6980, h0, ⟨fun i _ => ?_, fun v wed_100 exists_det_difference_representation => ?_⟩, fun i _ => ?_, ?_⟩
  · rcases i with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact h_le_4905
    · change aeval x (if l = o then X (marked_index_space.exists_geometric_bound_of_generators l) - 1 else 0) = 0
      split_ifs with hl
      · rw [map_sub, aeval_X, map_one]
        change ζ l - 1 = 0
        rw [hl, ho, sub_self]
      · exact map_zero _
    · change aeval x (X (marked_index_space.exists_factor_cyclic_quotient l b) * X (marked_index_space.exists_geometric_bound_of_generators b.1) - X (marked_index_space.exists_geometric_bound_of_generators l)) = 0
      simp only [map_sub, map_mul, aeval_X]
      change ζ l / ζ b * ζ b - ζ l = 0
      rw [div_mul_cancel₀ _ (hb b), sub_self]
    · change aeval x (X (marked_index_space.shift l b) - 1 - X (marked_index_space.exists_factor_cyclic_quotient l b)) = 0
      simp only [map_sub, map_one, aeval_X]
      change 1 + ζ l / ζ b - 1 - ζ l / ζ b = 0
      ring
    · change aeval x (X (marked_index_space.exists_etale_principal_quotient b) * X (marked_index_space.exists_geometric_bound_of_generators b.1) ^ e - reindex_auxiliary_polynomial qs) = 0
      have hs : aeval x (reindex_auxiliary_polynomial (B := B) qs) = aeval ζ (specialise_1 θ qs) := by
        rw [specialization_marked_coordinates, aeval_specialise]
        rfl
      rw [map_sub, map_mul, map_pow, aeval_X, aeval_X, hs]
      change aeval ζ (specialise_1 θ qs) / ζ b ^ e * ζ b ^ e - aeval ζ (specialise_1 θ qs) = 0
      rw [div_mul_cancel₀ _ (pow_ne_zero e (hb b)), sub_self]
  · have key : ∀ i ∉ coordinate_fiber o, directional_derivative_eval x v (auxiliary_substitution_1 (B := B) μ' qs e o i) = 0 := exists_det_difference_representation
    have hc : ∀ l, v (marked_index_space.exists_geometric_bound_of_generators l) = 0 := by
      intro l
      by_cases hl : l = o
      · have h := key (marked_index_space.exists_geometric_bound_of_generators o) fun h => (mem_coordinate_fiber_iff_ne o o).mp h rfl
        have hrel : auxiliary_substitution_1 (B := B) μ' qs e o (marked_index_space.exists_geometric_bound_of_generators o) = X (marked_index_space.exists_geometric_bound_of_generators o) - 1 := by
          simp [auxiliary_substitution_1, marked_index_space.exists_geometric_bound_of_generators]
        rw [hrel, directional_derivative_sub, directional_derivative_variable, directional_derivative_one_1, sub_zero] at h
        rw [hl]
        exact h
      · exact wed_100 _ ((mem_coordinate_fiber_iff_ne o l).mpr hl)
    have hθ : v marked_index_space.exists_aeval_compatible_specialization = 0 := by
      have h := key _ (marked_index_not_mem_coordinate_fiber o)
      have hrel : auxiliary_substitution_1 (B := B) μ' qs e o marked_index_space.exists_aeval_compatible_specialization =
          rename (fun _ : Unit => (marked_index_space.exists_aeval_compatible_specialization : marked_index_space r B)) μ' := rfl
      rw [hrel, directional_derivative_rename_unit] at h
      exact (mul_eq_zero.mp h).resolve_right h_loc_20070
    have combine_arithmetic_bounds : directional_derivative_eval x v (reindex_auxiliary_polynomial qs) = 0 := directional_derivative_eq_zero_of_vanishes x v fun l hl => by
      obtain ⟨i, -, rfl⟩ :=
        mem_vars_rename (fun o : Option (Fin (r + 1)) => o.elim marked_index_space.exists_aeval_compatible_specialization marked_index_space.exists_geometric_bound_of_generators) qs hl
      cases i with
      | none => exact hθ
      | some l => exact hc l
    have hq : ∀ l (b : B), v (marked_index_space.exists_factor_cyclic_quotient l b) = 0 := by
      intro l b
      have h := key _ (cyclic_index_not_mem_coordinate_fiber o l b)
      have hrel : auxiliary_substitution_1 (B := B) μ' qs e o (marked_index_space.exists_factor_cyclic_quotient l b) =
          X (marked_index_space.exists_factor_cyclic_quotient l b) * X (marked_index_space.exists_geometric_bound_of_generators b.1) - X (marked_index_space.exists_geometric_bound_of_generators l) := rfl
      simp only [hrel, directional_derivative_sub, directional_derivative_mul_3, directional_derivative_variable, hc, mul_zero, add_zero,
        sub_zero, aeval_X] at h
      exact (mul_eq_zero.mp h).resolve_right (hb b)
    have hs : ∀ l (b : B), v (marked_index_space.shift l b) = 0 := by
      intro l b
      have h := key _ (shift_not_mem_coordinate_fiber o l b)
      have hrel : auxiliary_substitution_1 (B := B) μ' qs e o (marked_index_space.shift l b) =
          X (marked_index_space.shift l b) - 1 - X (marked_index_space.exists_factor_cyclic_quotient l b) := rfl
      simpa only [hrel, directional_derivative_sub, directional_derivative_variable, directional_derivative_one_1, hq, sub_zero] using h
    have hd : ∀ b : B, v (marked_index_space.exists_etale_principal_quotient b) = 0 := by
      intro b
      have h := key _ (etale_index_not_mem_coordinate_fiber o b)
      have hrel : auxiliary_substitution_1 (B := B) μ' qs e o (marked_index_space.exists_etale_principal_quotient b) =
          X (marked_index_space.exists_etale_principal_quotient b) * X (marked_index_space.exists_geometric_bound_of_generators b.1) ^ e - reindex_auxiliary_polynomial qs := rfl
      have ten_101 : directional_derivative_eval x v (X (marked_index_space.exists_geometric_bound_of_generators (B := B) b.1) ^ e) = 0 :=
        directional_derivative_eq_zero_of_vanishes x v fun l hl => by
          have h' := vars_pow (X (marked_index_space.exists_geometric_bound_of_generators (B := B) b.1) : MvPolynomial (marked_index_space r B) ℤ) e hl
          rw [vars_X, Finset.mem_singleton] at h'
          rw [h']
          exact hc _
      simp only [hrel, directional_derivative_sub, directional_derivative_mul_3, directional_derivative_variable, ten_101, combine_arithmetic_bounds, mul_zero,
        add_zero, sub_zero, map_pow, aeval_X] at h
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero e (hb b))
    funext w
    rcases w with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact hθ
    · exact hc l
    · exact hq l b
    · exact hs l b
    · exact hd b
  · rcases i with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact Bounded_1.rename _ h_loc_6980
    · change Bounded_1 (G g) (if l = o then X (marked_index_space.exists_geometric_bound_of_generators l) - 1 else 0)
      split_ifs
      · exact Bounded_1.mono (by omega) (Bounded_1.fg_adjoin_and_is_transcendence_basis (degree_coeff_bound_variable _) (bounded_of_variable_or_constant 1))
      · exact bounded_zero_1 _
    · change Bounded_1 (G g) (X (marked_index_space.exists_factor_cyclic_quotient l b) * X (marked_index_space.exists_geometric_bound_of_generators b.1) - X (marked_index_space.exists_geometric_bound_of_generators l))
      exact Bounded_1.mono (by omega) (Bounded_1.fg_adjoin_and_is_transcendence_basis (Bounded_1.mul (degree_coeff_bound_variable _) (degree_coeff_bound_variable _))
        (Bounded_1.mono (by norm_num) (degree_coeff_bound_variable _)))
    · change Bounded_1 (G g) (X (marked_index_space.shift l b) - 1 - X (marked_index_space.exists_factor_cyclic_quotient l b))
      exact Bounded_1.mono (by omega) (Bounded_1.fg_adjoin_and_is_transcendence_basis (Bounded_1.fg_adjoin_and_is_transcendence_basis (degree_coeff_bound_variable _)
        (bounded_of_variable_or_constant 1)) (Bounded_1.mono (by norm_num) (degree_coeff_bound_variable _)))
    · change Bounded_1 (G g) (X (marked_index_space.exists_etale_principal_quotient b) * X (marked_index_space.exists_geometric_bound_of_generators b.1) ^ e - reindex_auxiliary_polynomial qs)
      have h1 := Bounded_1.mul (degree_coeff_bound_variable (marked_index_space.exists_etale_principal_quotient b))
        (bounded_var_pow (marked_index_space.exists_geometric_bound_of_generators (B := B) b.1) e)
      have h2 : Bounded_1 g (reindex_auxiliary_polynomial (B := B) qs) := Bounded_1.rename _ hq
      exact Bounded_1.mono (by omega)
        (Bounded_1.fg_adjoin_and_is_transcendence_basis (Bounded_1.mono (by omega) h1) (Bounded_1.mono (Nat.le_succ g) h2))
  · exact card_marked_index_le hG hr

end EffectiveForm_1

end Corollaries_1.GeneratedCotangent_1
