module
public import P.ExistsFiniteGeneratorsAffineImage_M60685

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}

theorem span_base_change_top [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] {K : Type} [Field K] [Algebra K L] {x : L}
    (hx : Transcendental analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x))
    (hK : adjoin analytic_growth_bound_of_local_estimates (Set.range fun f : K => R.exists_surjective_residue_map_1 (algebraMap K L f)) = ⊤) :
    Submodule.span analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ (Set.range fun f : K => R.exists_surjective_residue_map_1 (algebraMap K L f)) = ⊤ := by
  have := finite_dimensional_adjoin_transcendental hx
  set S := Set.range fun f : K => R.exists_surjective_residue_map_1 (algebraMap K L f)
  have hmul : ∀ {a b : ArithmeticCompatibility}, a ∈ S → b ∈ S → a * b ∈ S := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    by_cases hf : algebraMap K L f ∈ R.W
    · by_cases hg : algebraMap K L g ∈ R.W
      · exact ⟨f * g, by dsimp only; rw [map_mul, R.reduction_mul_of_le_one hf hg]⟩
      · exact ⟨0, by simp [R.residue_eq_zero_of_not_mem hg]⟩
    · exact ⟨0, by simp [R.residue_eq_zero_of_not_mem hf]⟩
  have bounded_field_representation_one : (1 : ArithmeticCompatibility) ∈ S := ⟨1, by simp⟩
  let M : Submonoid ArithmeticCompatibility := ⟨⟨S, hmul⟩, bounded_field_representation_one⟩
  have htop : adjoin analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ S = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ adjoin analytic_growth_bound_of_local_estimates S := hK ▸ IntermediateField.mem_top
    have hle : adjoin analytic_growth_bound_of_local_estimates S ≤ (adjoin analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ S).restrictScalars analytic_growth_bound_of_local_estimates :=
      adjoin_le_iff.2 fun s hs => subset_adjoin _ S hs
    exact hle hz
  have h := congrArg (fun E => Subalgebra.toSubmodule E.toSubalgebra) htop
  rw [adjoin_toSubalgebra_of_isAlgebraic fun s _ => Algebra.IsAlgebraic.isAlgebraic s,
    Algebra.adjoin_eq_span, show S = (M : Set ArithmeticCompatibility) from rfl, Submonoid.closure_eq] at h
  exact h

theorem DegreePreservingParameter.exists_finite_spanning_family [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] {K : Type} [Field K] [Algebra K L] {x : K}
    (hx : R.DegreePreservingParameter (algebraMap K L x))
    (hK : adjoin analytic_growth_bound_of_local_estimates (Set.range fun f : K => R.exists_surjective_residue_map_1 (algebraMap K L f)) = ⊤) :
    ∃ (n : ℕ) (y : Fin (n + 1) → K), R.IntegralDifferentialBasis (algebraMap K L x) fun j => algebraMap K L (y j) := by
  have := finite_dimensional_adjoin_transcendental hx.transcendental
  set S := Set.range fun f : K => R.exists_surjective_residue_map_1 (algebraMap K L f)
  obtain ⟨b, h_le_3715, hlo_136, hli⟩ := exists_linearIndependent analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 (algebraMap K L x)⟯ S
  have hfin : Finite b := hli.finite
  have eva_108 : Nonempty b := by
    by_contra hb
    rw [not_nonempty_iff, Set.isEmpty_coe_sort] at hb
    have h := hlo_136.trans (span_base_change_top hx.transcendental hK)
    rw [hb, Submodule.span_empty] at h
    exact bot_ne_top h
  obtain ⟨n, hn⟩ : ∃ n, Nat.card b = n + 1 := Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  let e : Fin (n + 1) ≃ b := ((Finite.equivFin b).trans (finCongr hn)).symm
  let y : Fin (n + 1) → K := fun j => (h_le_3715 (e j).2).choose
  have hy : (fun j => R.exists_surjective_residue_map_1 (algebraMap K L (y j))) = fun j => ((e j : b) : ArithmeticCompatibility) :=
    funext fun j => (h_le_3715 (e j).2).choose_spec
  refine ⟨n, y, hx, fun j => ?_, ?_, ?_⟩
  · by_contra h
    have h0 := hli.ne_zero (e j)
    rw [← congrFun hy j, R.residue_eq_zero_of_not_mem h] at h0
    exact h0 rfl
  · rw [hy]
    exact hli.comp e e.injective
  · rw [hy, show (fun j => ((e j : b) : ArithmeticCompatibility)) = Subtype.val ∘ e from rfl, Set.range_comp, e.range_eq_univ,
      Set.image_univ, Subtype.range_coe, hlo_136]
    exact span_base_change_top hx.transcendental hK

theorem DegreePreservingParameter.exists_lifted_field_basis [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] {x : L} (hx : R.DegreePreservingParameter x) :
    ∃ (n : ℕ) (y : Fin (n + 1) → L), R.IntegralDifferentialBasis x y := by
  obtain ⟨n, y, h⟩ := DegreePreservingParameter.exists_finite_spanning_family (K := L) (x := x)
    (by rwa [Algebra.algebraMap_self, RingHom.id_apply]) (by
    rw [eq_top_iff]
    intro z _
    obtain ⟨f, -, rfl⟩ := R.exists_residue_factorization_preimage z
    exact subset_adjoin _ _ ⟨f, by simp only [Algebra.algebraMap_self, RingHom.id_apply]⟩)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  exact ⟨n, y, h⟩

theorem ResidueFieldGeneration.exists_lifted_field_basis [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] {K : Type} [Field K] [Algebra K L] (h : R.ResidueFieldGeneration K) :
    ∃ (x : K) (n : ℕ) (y : Fin (n + 1) → K), R.IntegralDifferentialBasis (algebraMap K L x) fun j => algebraMap K L (y j) := by
  obtain ⟨x, hx⟩ := h.exists_dedekind_data
  exact ⟨x, hx.exists_finite_spanning_family h.adjoin_eq_top_of_consecutive_orders⟩

theorem DegreePreservingParameter.lifted_power_basis [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] {x y : L} (hx : R.DegreePreservingParameter x) (hy : y ∈ R.W)
    (hgen : adjoin analytic_growth_bound_of_local_estimates {R.exists_surjective_residue_map_1 x, R.exists_surjective_residue_map_1 y} = ⊤) :
    R.IntegralDifferentialBasis x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ) := by
  have := finite_dimensional_adjoin_transcendental hx.transcendental
  have htop : analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯⟮R.exists_surjective_residue_map_1 y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := analytic_growth_bound_of_local_estimates), adjoin_simple_adjoin_simple]
    exact hgen
  have hint : IsIntegral analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ (R.exists_surjective_residue_map_1 y) := .of_finite _ _
  have exists_weighted_homogeneous_monic_relation : (minpoly analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ (R.exists_surjective_residue_map_1 y)).natDegree = finrank k⟮x⟯ L := by
    rw [← adjoin.finrank hint, htop, finrank_top', hx.finrank_eq]
  have hli : LinearIndependent analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ fun j : Fin (finrank k⟮x⟯ L) => R.exists_surjective_residue_map_1 y ^ (j : ℕ) := by
    rw [← exists_weighted_homogeneous_monic_relation]
    exact linearIndependent_pow _
  have hres : (fun j : Fin (finrank k⟮x⟯ L) => R.exists_surjective_residue_map_1 (y ^ (j : ℕ))) =
      fun j : Fin (finrank k⟮x⟯ L) => R.exists_surjective_residue_map_1 y ^ (j : ℕ) :=
    funext fun j => R.residue_map_pow _ _
  refine ⟨hx, fun j => pow_mem hy _, ?_, ?_⟩
  · rw [hres]
    exact hli
  · rw [hres]
    exact hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hx.finrank_eq])

theorem DegreePreservingParameter.exists_lifted_power_basis [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] {x : L} (hx : R.DegreePreservingParameter x)
    (hs : valuation_tuple_condition analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)) :
    ∃ y ∈ R.W, R.IntegralDifferentialBasis x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ) := by
  have := finite_dimensional_adjoin_transcendental hx.transcendental
  have : Algebra.IsSeparable analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ ArithmeticCompatibility := hs.2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ ArithmeticCompatibility
  obtain ⟨y, hy, rfl⟩ := R.exists_residue_factorization_preimage α
  refine ⟨y, hy, hx.lifted_power_basis hy ?_⟩
  rw [← adjoin_simple_adjoin_simple, hα, restrictScalars_top]

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1
