import P.WeightedIrreducibilityBounds_M28496

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.bounded_affine_hypersurface_realization
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : coefficient_family_condition_1 r} {s : Finset (coefficient_family_condition_1 r)} {col I : Finset (Fin r)} {i : Fin r}
variable {𝓜 h_arg_12442 : Set (coefficient_family_condition_1 r)} {I' : Fin 2 → Finset (Fin r)} {β : Finset (coefficient_family_condition_1 r)} (a : 𝓜 ⊆ h_arg_12442) (b : ∀ μ ∈ h_arg_12442, μ ∈ 𝓜 ∨ -μ ∈ 𝓜)
include b
theorem pm {P : coefficient_family_condition_1 r → Prop} (h : ∀ μ ∈ 𝓜, P μ) (k : ∀ μ, P (-μ) → P μ) : ∀ μ ∈ h_arg_12442, P μ :=
  fun μ m => (b μ m).elim (h μ) fun e => k μ (h _ e)
include a
theorem OrthogonalParitySystem.pm (t : OrthogonalParitySystem A 𝓜 I I' β) : OrthogonalParitySystem A h_arg_12442 I I' β := ⟨t.sub, fun v m => (t.eventually_exists_algebraic_model v m).imp_right (And.imp_left fun h =>
  bounded_affine_hypersurface_realization.pm b h (by simp)), fun i v => bounded_affine_hypersurface_realization.pm b (t.norm_kronecker_eq_mul i v) (by simp), fun v => bounded_affine_hypersurface_realization.pm b (t.tr v) fun μ => by
    rw [dotProduct_neg, neg_ne_zero]; exact id, fun i => (t.nd i).imp fun _ => And.imp_left (a ·)⟩
theorem RootEnumerationCertificate.pm (t : RootEnumerationCertificate A 𝓜) : RootEnumerationCertificate A h_arg_12442 :=
  let ⟨ϖ, s, col, I', β, π, t⟩ := t
  ⟨ϖ, s, col, I', β, π, t.ws, t.matrix_reduction_of_auxiliary_bounds.pm a b, bounded_affine_hypersurface_realization.pm b t.mu fun μ ⟨h, n, k⟩ => ⟨by simpa using h, -n - 1, fun i m u v => by
    have := k i m u v
    rw [dotProduct_neg] at this
    omega⟩, t.cd, t.pr, t.cr, fun i => let ⟨n, g, β', c, d⟩ := t.split_frame_polynomial_bound i
      ⟨n, g, β', c.pm a b, d.operator_relations_of_anticommutation, d.ex, d.sep, bounded_affine_hypersurface_realization.pm b d.iso fun μ => by simp only [dotProduct_neg, neg_inj]; exact id⟩⟩

end finite_scale_index.bounded_affine_hypersurface_realization
