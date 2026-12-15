import P.ExistsMultipleOfEigenvalueMem_M99354
import P.AevalPderivPolynomialAeval_M61288
import P.HasDerivAtChartAffineLine_M15936
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology SmoothHypersurfaces_1
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace PolynomialDerivative_1
variable {N k : ℕ}

theorem derivative_of_vanishing_curve {d : ℕ} {G : E k → GeneratedDegreeBound N} {t v : E k} (hG : ∀ᶠ s in 𝓝 t, (G s).IsHomogeneous d)
    (hc : ∀ α, DifferentiableAt ℂ (fun s => (G s).coeff α) t) {γ : ℂ → E N} {ν : E N} (g : HasDerivAt γ ν 0)
    (z : ∀ᶠ s in 𝓝 (0 : ℂ), eval (γ s) (G (t + s • v)) = 0) : ∑ i, eval (γ 0) (pderiv i (G t)) * ν i +
      eval (γ 0) (∑ α ∈ Finset.finsuppAntidiag Finset.univ d, monomial α (fderiv ℂ (fun s => (G s).coeff α) t v)) = 0 := by
  have l := exists_branched_fibers_and_pullback t v
  have e : t = t + (0 : ℂ) • v := by simp
  have a : ∀ α, HasDerivAt (fun s : ℂ => (G (t + s • v)).coeff α - (G t).coeff α)
      (fderiv ℂ (fun s => (G s).coeff α) t v) 0 := fun α => ((hc α).hasFDerivAt.comp_hasDerivAt_of_eq 0 l e).sub_const _
  have F := (box_residue.aev_100 g (G t)).fun_add (HasDerivAt.fun_sum (u := Finset.finsuppAntidiag Finset.univ d)
    fun α _ => (a α).fun_mul (box_residue.aev_100 g (monomial α 1)))
  have t1 : Tendsto (fun s : ℂ => t + s • v) (𝓝 0) (𝓝 t) := by simpa using l.continuousAt.tendsto
  have := F.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (by
    filter_upwards [t1.eventually hG, z] with s p q
    rw [box_residue.exp p] at q
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [q, ← box_residue.exp hG.self_of_nhds, zero_sub, add_neg_cancel]))
  simpa only [← e, sub_self, zero_mul, add_zero, map_sum, eval_monomial, one_mul] using this

end PolynomialDerivative_1

theorem finite_type_condition_of_differentiability : homogeneous_elimination_differential_condition → analytic_section_differentiability_condition → cone_linearization_iff_exists_derivable_curve := by
  intro ge cl n N k d a b J _ U G F y hy x hx v ν
  have bilinear_operation_bound : ∀ (γ : ℂ → E N) ν, HasDerivAt γ ν 0 → γ 0 = x → (∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ con_100 (G (y + t • v))) →
      ∀ j, bounded_relation_complexity_comp (G y) x ν j + eval x (has_deriv_at_matrix_subst d G y v j) = 0 := fun γ ν g e z j => by
    have h := PolynomialDerivative_1.derivative_of_vanishing_curve (G := fun s => G s j) (d := d) (t := y) (v := v)
      (Eventually.mono (F.isOpen.mem_nhds hy) fun s m => F.form s m j)
      (fun α => (F.holo j α y hy).differentiableAt) g (z.mono fun s m => m.2 j)
    rw [e] at h
    exact h
  refine ⟨fun h => ?_, fun ⟨γ, g, e, z⟩ => bilinear_operation_bound γ ν g e z⟩
  obtain ⟨Ω, D, O, l, L, P, g, h_mem_2487, hO, sub, hl⟩ := ge n N k d a b J U G F y hy x hx
  exact PolynomialDerivative_1.exists_local_pairing_coordinates g hx h_mem_2487 hl hO
    (fun t m z c s s0 => (((cl N J (G t) z).2.2.2.2 d (F.form t (sub m)) c).2 s s0).1) bilinear_operation_bound h

end ProjectiveVarieties_1.centralizes_rational_vector
