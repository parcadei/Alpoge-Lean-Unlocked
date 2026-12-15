import P.Bounded_M84505

noncomputable section
namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V WithZero SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor separates_subsets
open scoped Classical

namespace ValuationSum
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem exists_finite_generators_affine_image {Φ : MarkedFamilyRationalFunctions} {d : Derivation K L L} (S : RelativeDifferentialPointData Φ d) (Δ : PowerSeriesFrobeniusLift K L) (g : ℕ) (x : PadicComplexValuation K L)
    (y : Fin m → PadicComplexValuation K L) (b : Set K) (h : Δ.BoundedFiltration g x y b) (h' : AuxiliarySizeBounds S x Δ.u b) :
    ∃ s : Finset K, ↑s ⊆ b ∧ ∀ b' : Set K, ↑s ⊆ b' → Δ.BoundedFiltration g x y b' ∧ AuxiliarySizeBounds S x Δ.u b' := by
  obtain ⟨i, a, hi⟩ := h'
  let t : Set K := ((Set.range fun i => x.ev (Δ.w i)) ∪
    Set.range fun p : Fin Δ.n × Fin Δ.n × Fin Δ.n => Δ.q p.1 p.2.1 p.2.2) ∪
    ((Set.range fun p : Set.Icc (2 * g) (4 * g + 1) × Fin m => (y p.2).ev (Δ.z p.1)) ∪
      Set.range fun j => x.ev (d Δ.u ^ Φ.k * S.B j / S.A i))
  have exists_common_period_mod_ideal : t.Finite := ((Set.finite_range _).union (Set.finite_range _)).union
    ((Set.finite_range _).union (Set.finite_range _))
  refine ⟨exists_common_period_mod_ideal.toFinset, ?_, fun b' hb => ?_⟩
  · rw [exists_common_period_mod_ideal.coe_toFinset]
    rintro _ ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩ | ⟨p, rfl⟩)
    exacts [h.1 _, h.2.1 _ _ _, h.2.2 _ p.1.2 _, (hi p).2]
  · rw [exists_common_period_mod_ideal.coe_toFinset] at hb
    exact ⟨⟨fun i => hb (.inl (.inl ⟨i, rfl⟩)), fun i a a' => hb (.inl (.inr ⟨(i, a, a'), rfl⟩)),
      fun k hk j => hb (.inr (.inl ⟨(⟨k, hk⟩, j), rfl⟩))⟩, i, a, fun j => ⟨(hi j).1, hb (.inr (.inr ⟨j, rfl⟩))⟩⟩

end ValuationSum

theorem number_field_integer_bound_1 (h : PolynomialSpanHypotheses) : FiniteSpanBounds.SeparatingFormFamily := by
  intro K L _ _ _ _ _ _ Φ d S m x y ap hg low
  have ex : ∀ W : ValuationSubring K, ∃ (Δ : PowerSeriesFrobeniusLift K L) (s : Finset K), Set.range (Rat.cast : ℚ → K) ⊆ W →
      Δ.Num_100 (prime_matrix_condition_of_siegel_geometry K L) x ∧ ↑s ⊆ (W : Set K) ∧
        ∀ b' : Set K, ↑s ⊆ b' → Δ.BoundedFiltration (prime_matrix_condition_of_siegel_geometry K L) x y b' ∧ AuxiliarySizeBounds S x Δ.u b' := fun W => by
    by_cases hW : Set.range (Rat.cast : ℚ → K) ⊆ W
    · obtain ⟨Δ, good, wi, lie_representation_subquotient⟩ := h.polynomial_data_7 K L W (fun q => hW ⟨q, rfl⟩) Φ d S m x y ap hg low
      obtain ⟨s, hs⟩ := ValuationSum.exists_finite_generators_affine_image S Δ _ x y _ wi lie_representation_subquotient
      exact ⟨Δ, s, fun _ => ⟨good, hs⟩⟩
    · exact ⟨⟨0, 0, 0, 0, 0⟩, ∅, fun c => (hW c).elim⟩
  choose Δ s hs using ex
  obtain ⟨T, hT, local_orbit_comparison⟩ := (h.hypersurface_valuation_condition_4 K).2 _ s fun W hW => (hs W hW).2.1
  refine ⟨T.image Δ, fun Δ' h' => ?_, fun W hW => ?_⟩
  · obtain ⟨W, w, rfl⟩ := Finset.mem_image.1 h'
    exact (hs W (hT W w)).1
  · obtain ⟨W', w, le⟩ := local_orbit_comparison W (Set.range_subset_iff.2 hW)
    exact ⟨Δ W', Finset.mem_image_of_mem _ w, (hs W' (hT W' w)).2.2 _ le⟩

end w_arith.UniformTestBounds.FiniteSpanBounds
