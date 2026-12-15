import P.AnalyticAtMatrixOf_M60607
import P.ExplicitInequalities_M86570

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K ComplexTorusAction

variable {e C : ℕ → ℕ → ℕ} {d G : ℕ} {Γ : Subgroup (RingAut ℂ)}

private theorem le_iterate_of_growth (j : ℕ) (x : ℕ × ℕ × ℕ) : x.2.2 ≤ ((ridout_reduction_of_small_coordinates e C d G)^[j] x).2.2 := by
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih => exact le_trans (by simp only [ridout_reduction_of_small_coordinates]; omega) (ih (ridout_reduction_of_small_coordinates e C d G x))

private theorem ArithmeticComplexityBounds.mono {g k} {X : ComplexTorusAction g k Γ} {D D' H H'} (h : X.ArithmeticComplexityBounds D H) (hD : D ≤ D') (hH : H ≤ H') :
    X.ArithmeticComplexityBounds D' H' := by
  obtain ⟨⟨L, _, _, i, y, a, b, c⟩, S, s, t⟩ := h
  exact ⟨⟨L, _, ‹_›, i, y, a, b.trans hD, c.trans hH⟩, S, s, t.trans hH⟩

theorem dedekind_condition_of_prime : dedekind_integrality_condition_17 → number_field_ideal_condition_15 → linear_period_action_of_rank_failure → torus_hom_lifting → field_bound_of_weighted_order → coordinate_weight_condition := by
  intro rules theta_bound_sq zero restrict low e C height_bound_of_log_estimate G Γ X d a η i₀ hd fixed height
  have h_loc_230 := height.1
  suffices key : ∀ j g k (Y : ComplexTorusAction g k Γ) (φ : Hom Y X) b ν B, g < j → g ≤ G → φ.PolarizedTorusEmbedding → 0 < ν →
      ν • a - φ.real b ∈ X.period_subgroup_locus → X.directional_order_condition a ((ridout_reduction_of_small_coordinates e C d G)^[j] (k, ν, B)).2.2 η from
    key _ G 1 X (.analytic_at_matrix_of X) a 1 1 G.lt_succ_self le_rfl Hom.polarized_torus_embedding_of_matrix one_pos (by simp [Hom.analytic_at_matrix_of])
  intro j
  induction j with
  | zero => exact fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro g k Y φ b ν B hj hG hφ finset_spec hb
    have up := le_iterate_of_growth (e := e) (C := C) (d := d) (G := G) j (ridout_reduction_of_small_coordinates e C d G (k, ν, B))
    rw [Function.iterate_succ_apply]
    change B + k + ν + ν ^ 2 * height_degree_bound e C d (G + k) ≤ _ at up
    obtain ⟨f₁, h₁⟩ := (rules _ _ _ X a η fixed).2 ν _ finset_spec.ne' hb
    obtain ⟨p₁, p₂⟩ := theta_bound_sq _ _ _ X _ _ Y φ b hφ
    have f₂ := p₁.1 f₁
    rcases eq_or_ne g 0 with rfl | g₀
    · exact ⟨ν, finset_spec, by omega, .inl (by rwa [Subsingleton.elim b 0, map_zero, sub_zero] at hb)⟩
    by_cases test : Y.vector_rank_condition (degree_threshold_2 e C d (G + k)) b
    · have one : 1 ≤ ν ^ 2 := Nat.one_le_pow _ _ finset_spec
      refine ⟨ν, finset_spec, by omega, .inr ⟨g, hG, k, by omega, Y, φ, b, hφ, hb, ArithmeticComplexityBounds.mono
        (low e C height_bound_of_log_estimate _ _ _ Y d _ b _ g₀ (by omega) i₀ hd f₂ ((p₂ i₀ f₂ _).1 (h₁ height)) test) (by nlinarith) ?_⟩⟩
      rw [← mul_assoc, mul_comm _ (_ ^ 2)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_add_self.trans up) h_loc_230
    obtain ⟨p, q, hp, hq, x, hx⟩ := zero _ _ _ Y (degree_threshold_2 e C d (G + k)) (G + k + degree_threshold_2 e C d (G + k)) b (by omega)
      (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) (even_two_mul _) f₂ test
    obtain ⟨g', hg', Y', φ', hφ', range⟩ := restrict _ _ _ Y _ p q (Nat.factorial_ne_zero _) hp hq
    obtain ⟨b', hb'⟩ := range x
    refine ih g' _ Y' (φ.comp φ') b' _ _ (by omega) (by omega) (hφ.comp hφ') (mul_pos finset_spec (Nat.factorial_pos _)) ?_
    have := add_mem (nsmul_mem hb (logarithmic_error_term (G + k + degree_threshold_2 e C d (G + k))).factorial) (φ.real_map_mem_period_subgroup_1 hx)
    rw [map_sub, map_nsmul, ← hb', smul_sub, sub_add_sub_cancel, ← mul_smul, mul_comm] at this
    exact this

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
