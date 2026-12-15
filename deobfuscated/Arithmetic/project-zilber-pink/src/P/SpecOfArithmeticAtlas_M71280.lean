import P.MemHomogeneousSystem_M78420

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : IsHypersurfacePresentation} {y b : complex_coordinate_condition D.n ℝ} {w : complex_coordinate_condition D.n ℂ}

theorem spec_of_arithmetic_atlas : N.special_locus_height_condition := fun D y h H m => by
  have p := mem_homogeneous_system_1 h
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def p) (((mem_fiber_iff p).1 m).sym p)
  obtain ⟨t, t1, o, k⟩ := spec p ((mem_fiber_iff p).1 m) c
  let σ : Fin t.card ≃ t := Fin.revPerm.trans (t.orderIsoOfFin rfl).toEquiv
  have o' : CommutingAdjointFamily_1 D.L y fun i => c.E (σ i) *ᵥ y := ⟨fun i j => ⟨(o.adjoint_commutator_estimate _ _).1, fun d => (o.adjoint_commutator_estimate _ _).2 (σ.injective.ne d)⟩, fun i => by
    rw [σ.sum_comp fun a => c.E a *ᵥ y + affine_map_intertwines D.L y *ᵥ c.E a *ᵥ y]; exact o.com_108 _, fun i => o.sl2 _⟩
  exact ⟨_, _, fun i => σ i, fun i j d => (t.orderIsoOfFin rfl).strictMono (Fin.rev_lt_rev.2 d), fun i => t1 _ (σ i).2,
    ⟨o'.adjoint_commutator_estimate, o'.com_108, o'.sl2, o'.aeval_zero_of_universal_vanishing p⟩, k.trans ((σ.sum_comp _).symm.trans (sum_congr rfl fun i _ => by
      rw [siegel_lattice_integrality, smul_smul, mul_comm]; rfl))⟩


end finite_scale_index.L
