import P.ReductionAndAtlasHypotheses_M18148
import P.PowMulMemOfSpanMulLe_M78605
set_option autoImplicit false

namespace ProjectiveVarieties_1
open MvPolynomial SmoothHypersurfaces_1
namespace ValuedIntermediateField_2
variable {k K σ τ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (ε : τ ≃ σ) {D : σ → Derivation k K K}

theorem exists_valuation_comparison_family {z : σ → K} (h : UniformBounds_1.OrthogonalTripotentDecomposition z D) : UniformBounds_1.OrthogonalTripotentDecomposition (z ∘ ε) (D ∘ ε) :=
  ⟨h.fg, (isTranscendenceBasis_equiv ε).2 h.tb, fun a b => (h.dual (ε a) (ε b)).trans (if_congr ε.apply_eq_iff_eq rfl rfl)⟩

theorem g_of_lefschetz_and_symmetric_operators {m : ℕ} {g : K} (h : UniformBounds_1.PairedRepresentationBounds D m (fun _ => 1) g) : UniformBounds_1.PairedRepresentationBounds (D ∘ ε) m (fun _ => 1) g := fun O o => by
  obtain ⟨u, a, b⟩ := h O o
  have e : ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound (D ∘ ε) (u ∘ ε) = ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound D u := Matrix.det_submatrix_equiv_self ε (Matrix.of fun a b => D a (u b))
  exact ⟨u ∘ ε, fun i => a _, by rw [e]; exact b⟩

theorem on {N d : ℕ} {J : Type} {G : J → is_polynomial_map N k} {x : Fin N → K} (hG : ∀ j, (G j).IsHomogeneous d) (h : DifferentialCoordinateSystem G x) : power_series_evaluation_condition (gen G) (algebraMap k K) x := by
  have le : gen G ≤ RingHom.ker (aeval x : is_polynomial_map N k →ₐ[k] K) := Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    exact (h.2 _ d (hG j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩)
  exact ⟨h.1, fun f m => le m⟩
end ValuedIntermediateField_2
open ValuedIntermediateField_2

theorem valuation_condition_of_integral : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → integrally_closed_of_smooth_domain → valuation_absolute_value_condition_2 → Integral → homogeneous_representation_of_paired_bounds := by
  intro o _ exists_unit_intertwiner_2 cs int N n d E R J _ _ _ _ _ G l S x D hG pt a b e γ a0 exi_122 cont_diff_at_smul_fderiv_apply can
  obtain ⟨e₀, u, u0, hu⟩ := o.reg N E J G (fun _ => d) hG
  have weierstrass_invariants_and_torsion_mem : ideal_generation_bound e₀ (gen (eval_eq_zero_of_aeval_eq_zero_of_indep (RingHom.id E) G)) := hu E (RingHom.id E) u0
  rw [show eval_eq_zero_of_aeval_eq_zero_of_indep (RingHom.id E) G = G from _root_.funext fun j => map_id (G j)] at weierstrass_invariants_and_torsion_mem
  refine ⟨e₀, fun k hk g hg => ?_⟩
  have h_loc_15331 : UniformBounds_1.OrthogonalTripotentDecomposition (Sum.elim Empty.elim fun u : Unit × Fin n => x (S u.2)) (D ∘ exi_112 n) := by
    have := exists_valuation_comparison_family (exi_112 n) pt.frame
    rwa [show (x ∘ S) ∘ exi_112 n = Sum.elim Empty.elim fun u : Unit × Fin n => x (S u.2) from _root_.funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have top : IntermediateField.adjoin E (Set.range (Fin.elim0 : Fin 0 → R) ∪ Set.range fun u : Unit × Fin N => x u.2) = ⊤ :=
    top_le_iff.1 (pt.top.ge.trans (IntermediateField.adjoin.mono _ _ _ (by
      rintro _ ⟨i, rfl⟩
      exact .inr ⟨((), i), rfl⟩)))
  obtain ⟨t, P, hP⟩ := scale_separation_estimates_1 (E := E) (x := x) (z := g * aeval x (recursive_weight_bound γ l S) ^ k) (k := b * k) fun l' n0 => by
    have := exists_valuation_extension_adjoin pt.one pt.top n0
    have s : Algebra.Smooth E (Algebra.adjoin E (Set.range fun i => x i / x l')) := cs N _ d E R J G x l' hG cont_diff_at_smul_fderiv_apply pt.tangent_finrank_eq_trdeg_of_adjoin_eq_top n0
    have := exists_unit_intertwiner_2 E (Algebra.adjoin E (Set.range fun i => x i / x l'))
    refine pow_mul_mem_of_span_mul_le _ fun O hO => coordinate_derivative_of_simple_root O a0 ?_
    have q := int N n d a b e 0 (a * k) E E R J Empty Unit (algebraMap E R) G γ l S Empty.elim Fin.elim0 (fun _ => x) (D ∘ exi_112 n) g hG can
      (fun _ => ⟨on hG pt.tangent_finrank_eq_trdeg_of_adjoin_eq_top, pt.one⟩) (fun c => Subalgebra.algebraMap_mem _ c) (fun i => i.elim0) top h_loc_15331 (g_of_lefschetz_and_symmetric_operators (exi_112 n) hg) O (fun _ => l')
      (fun c => hO _ (Subalgebra.algebraMap_mem _ c)) (fun i => i.elim0) fun _ => ⟨n0, fun j => hO _ (Algebra.subset_adjoin ⟨j, rfl⟩)⟩
    rw [Fintype.prod_unique, ← aeval_def] at q
    rw [mul_div_assoc, pow_mul, ← div_pow, mul_pow, ← pow_mul, mul_comm k a]
    exact q
  obtain ⟨f, f1, f2⟩ := (weierstrass_invariants_and_torsion_mem (b * k) (hk.le.trans (Nat.le_mul_of_pos_left k exi_122))).2 t P (fun i => (hP i).1) fun i j =>
    (pt.tangent_finrank_eq_trdeg_of_adjoin_eq_top.2 _ _ (((isHomogeneous_X_pow j t).mul (hP i).1).sub ((isHomogeneous_X_pow i t).mul (hP j).1))).2 (by
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, (hP i).2, (hP j).2]
      ring)
  refine ⟨f, f1, ?_⟩
  have z := (pt.tangent_finrank_eq_trdeg_of_adjoin_eq_top.2 _ _ ((hP l).1.sub ((isHomogeneous_X_pow l t).mul f1))).1 (f2 l)
  rw [map_sub, map_mul, map_pow, aeval_X, (hP l).2, pt.one, one_pow, one_mul, one_mul] at z
  exact (sub_eq_zero.1 z).symm

end ProjectiveVarieties_1
