module

public import P.ModelLiftingPrinciples_M00923

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.V.EffectiveForm_1
open w_arith.translated_modular_norm (number_field_log_bound)
open Fintype (card)

private theorem one_le_number_field_log_bound_1 (F : Type) [Field F] [NumberField F] : 1 ≤ number_field_log_bound F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  simpa [number_field_log_bound] using Real.log_nonneg h

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {q : MvPolynomial σ ℤ} (h : Bounded_1 g q)
    (hg : g ≤ g') : Bounded_1 g' q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem bounded_total_degree_add_coeff_sum {σ : Type} (q : MvPolynomial σ ℤ) :
    Bounded_1 (q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs) q :=
  ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self).le⟩

private theorem polynomial_ideal_relation_mono {ι ζ φ : Type} {I : Ideal (MvPolynomial ι ℤ)} {z : φ → ζ → ι}
    {β : φ → ι} {k k' : ℕ} (h : polynomial_ideal_relation I z β k) (hk : k ≤ k') : polynomial_ideal_relation I z β k' := by
  intro p _ hp x₀ hx₀ hβ
  obtain ⟨R, hR, eva_108, heq⟩ := h p (hk.trans_lt hp) x₀ hx₀ hβ
  refine ⟨R, fun f => ?_, eva_108, heq⟩
  have hle : weight_filtration_1 p (fun _ : ζ => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k ≤ weight_filtration_1 p _ _ 1 k' :=
    restrictSupport_mono _ fun a (ha : _ ≤ (k : ℝ)) => ha.trans (by exact_mod_cast hk)
  exact hle (hR f)

theorem number_field_polynomial_condition_207 : number_field_polynomial_condition_137 := by
  intro _ G hG h_loc_22416 ι ζ φ _ _ _ I z β k hk d δ hδ C
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian I : I.FG)
  have hsize : ∀ q ∈ S, q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs ≤
      S.sup fun q => q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs :=
    fun q hq => Finset.le_sup
      (f := fun q => q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs) hq
  set g := card ι + card ζ + card φ + k + d + ⌈C / δ⌉₊ + 1 +
    S.sup fun q => q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g)
  have h_loc_20745 : C ≤ g * g * δ := by
    have h1 : C / δ ≤ g := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈C / δ⌉₊ ≤ g))
    calc C = C / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ g * δ := by gcongr
      _ ≤ g * g * δ := by gcongr; nlinarith
  have hne_106 : (0 : ℝ) < G g := by
    exact_mod_cast (pow_pos (by omega) _).trans_le (hG.2 g)
  have hρ : (0 : ℝ) < g * δ / G g := by positivity
  refine ⟨g * δ / G g, hρ, fun F _ _ hd J t a b hD hI hh hβ hw wed_100 => ?_⟩
  have blo_104 : 0 ≤ J := (pos_of_mul_pos_right ((one_le_number_field_log_bound_1 F).trans hD |>.trans_lt' one_pos) hρ.le).le
  have hlo_136 : Ideal.span (S : Set (MvPolynomial ι ℤ)) = I := hS
  have h_loc_19600 : ∀ l, ht (t l) ≤ g * (g * δ * J) := fun l =>
    (hh l).trans (by nlinarith [mul_le_mul_of_nonneg_right h_loc_20745 blo_104])
  have key := h_loc_22416 ι ζ φ S z β g (by omega)
    (fun q hq => effective_form_bound_mono (bounded_total_degree_add_coeff_sum q) ((hsize q hq).trans (by omega)))
    (hlo_136 ▸ polynomial_ideal_relation_mono hk (by omega)) F (by rw [hd]; omega) (g * δ * J) t a b
    (by rw [mul_comm (G g : ℝ), ← le_div_iff₀ hne_106]; convert hD using 1; ring)
    (fun q hq => hI q (hlo_136 ▸ Ideal.subset_span hq)) (fun f i => h_loc_19600 _)
    (fun f => ⟨hβ f, h_loc_19600 _⟩) hw (fun v i => ?_)
  · rw [mul_assoc] at key
    exact lt_of_mul_lt_mul_left key (by positivity)
  · rcases (apply_nonneg v (t (z (a v) i))).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero, mul_zero]
      positivity
    · have := (Real.log_le_iff_le_exp hpos).2 (wed_100 v i)
      calc (G g : ℝ) * Real.log (v (t (z (a v) i))) ≤ G g * (g * δ / G g * J) := by gcongr
        _ = g * δ * J := by field_simp

end w_arith.scalar_extension_condition_1.EffectiveForm_1
