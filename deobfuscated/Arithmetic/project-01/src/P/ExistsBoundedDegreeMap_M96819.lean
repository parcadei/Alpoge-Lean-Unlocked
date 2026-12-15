import P.ValuationReductionLaws_M50898
import P.BoundedDoubledCoordinates_M36364

set_option autoImplicit false

open MvPolynomial

namespace SmoothHypersurfaces_1
namespace SiegelTransformationBounds
variable {n d : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem exists_map_of_cone_preserving (f : A →+* B) (x : bounded_family_indices n d → A) : map f (weighted_eval_linear x) = weighted_eval_linear (f ∘ x) := by
  simp only [weighted_eval_linear, map_sum, map_monomial, Function.comp]

theorem hom (x : bounded_family_indices n d → A) : (weighted_eval_linear x).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun α _ =>
  isHomogeneous_monomial _ ((Finsupp.degree_eq_sum _).trans (Finset.mem_finsuppAntidiag.1 α.2).1)

theorem co {L : Type} [Field L] (O : ValuationSubring L) (x : bounded_family_indices n d → L) : (∀ α, (weighted_eval_linear x).coeff α ∈ O) ↔ ∀ i, x i ∈ O := by
  simp only [weighted_eval_linear, coeff_sum, coeff_monomial]
  refine ⟨fun h i => ?_, fun h α => sum_mem fun i _ => ?_⟩
  · simpa [Subtype.coe_inj] using h i
  · split_ifs
    exacts [h i, zero_mem O]

theorem exists_bounded_degree_map (el : arithmetic_action_intermediate_valuation) (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) (gi : valuation_restriction_condition_88) (n d : ℕ) : ∃ (s : ℕ) (ψ : Fin s → MvPolynomial (bounded_family_indices n d) ℚ),
    ∀ (L : Type) [Field L] [CharZero L] (O : ValuationSubring L) (y : bounded_family_indices n d → L), d ≠ 0 → (d : L)⁻¹ ∈ O →
      (iterated_derivative_bound O (weighted_eval_linear y) ↔ (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) := by
  obtain ⟨e⟩ := el n d
  refine ⟨e.s, fun l => val (weighted_eval_linear (X : bounded_family_indices n d → MvPolynomial (bounded_family_indices n d) ℚ)) (e.φ l), fun L _ _ O y d0 h => ?_⟩
  have q := ((exists_subst_hom_preserving_constant n _ (weighted_eval_linear (X : bounded_family_indices n d → MvPolynomial (bounded_family_indices n d) ℚ))).2.2.2.2.2.1 L (aeval y : MvPolynomial (bounded_family_indices n d) ℚ →ₐ[ℚ] L).toRingHom).2.2.2.1
  rw [exists_map_of_cone_preserving, show (aeval y : MvPolynomial (bounded_family_indices n d) ℚ →ₐ[ℚ] L).toRingHom ∘ X = y from _root_.funext (aeval_X y)] at q
  rw [gi n d e L O _ (hom y) ((bounded_doubled_coordinates O (natCast_mem O d)).2 ⟨Nat.cast_ne_zero.2 d0, h⟩), co]
  exact and_congr_right' (exists_congr fun l => by rw [q]; rfl)

end SiegelTransformationBounds
open SiegelTransformationBounds

theorem valuation_of_point_subgroup : arithmetic_action_intermediate_valuation → substitution_and_coefficient_derivation_laws → valuation_restriction_condition_88 → PointSubgroupData → valuation_approximation_condition_3 → valuation_restriction_condition_3 → valuation_bound_condition_3 := by
  classical
  intro el exists_subst_hom_preserving_constant gi fb admissible_weight_valuation_bound_1 group_action_of_lie_data n d K _ _ x d3 top
  obtain ⟨s, ψ, g⟩ := exists_bounded_degree_map el exists_subst_hom_preserving_constant gi n d
  have d0 : d ≠ 0 := by omega
  by_cases c : ∃ l, aeval x (ψ l) ≠ 0
  swap
  · refine ⟨1, (map_one _).trans_ne one_ne_zero, fun F Ω _ _ _ _ _ T _ => ⟨∅, fun y h z _ => ?_⟩⟩
    obtain ⟨-, l, e⟩ := (g F ⊤ y d0 trivial).1 (h ⊤ fun _ _ => trivial)
    exact (((bounded_doubled_coordinates ⊤ trivial).1 e).1 (z _ (by_contra fun u => c ⟨l, u⟩))).elim
  obtain ⟨F₀, e₀, s₀⟩ := (g K ⊤ x d0 trivial).2 ⟨fun _ => trivial, c.imp fun l u => (bounded_doubled_coordinates ⊤ trivial).2 ⟨u, trivial⟩⟩
  replace s₀ := ((exists_subst_hom_preserving_constant n _ F₀).2.2.2.2.2.1 K (⊤ : ValuationSubring K).subtype).2.2.2.2 s₀
  rw [e₀] at s₀
  obtain ⟨𝒯, fin, hT⟩ : ∃ 𝒯 : Set (Set K), 𝒯.Finite ∧ ∀ O : ValuationSubring K, Over ℚ O →
      ((∃ T ∈ 𝒯, T ⊆ O) ↔ (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := by
    refine ⟨_, Set.finite_range fun l : {l // aeval x (ψ l) ≠ 0} => insert (aeval x (ψ l))⁻¹ (Set.range x), fun O o => ?_⟩
    have m : (∀ i, x i ∈ O) → ∀ l, aeval x (ψ l) ∈ O := fun h l => eval₂_mem (fun _ _ => o _) h
    refine ⟨?_, fun ⟨h, l, e⟩ => ⟨_, ⟨⟨l, ((bounded_doubled_coordinates O (m h l)).1 e).1⟩, rfl⟩, Set.insert_subset ((bounded_doubled_coordinates O (m h l)).1 e).2 (Set.range_subset_iff.2 h)⟩⟩
    rintro ⟨_, ⟨l, rfl⟩, h⟩
    have h' : ∀ i, x i ∈ O := fun i => h (.inr ⟨i, rfl⟩)
    exact ⟨h', l, (bounded_doubled_coordinates O (m h' l)).2 ⟨l.2, h (.inl rfl)⟩⟩
  obtain ⟨p, m, τ, f, γ, ind, pair_eq_code_of_equality, al, fr⟩ := fb n d ℚ K _ 𝒯 d3 (hom x) s₀ fin fun T t O o u =>
    ⟨_, 1, (g K O x d0 (by simpa using o (d : ℚ)⁻¹)).2 ((hT O o).1 ⟨T, t, u⟩), ((exists_subst_hom_preserving_constant n _ _).1).symm⟩
  choose Q hQ using fun α => exists_common_denominator ind (al α)
  obtain ⟨u₀, w, u0, hw, hF⟩ := admissible_weight_valuation_bound_1 K _ s p m x ψ τ f top c ind pair_eq_code_of_equality fun O o => by simpa only [hT O o] using fr O o
  obtain ⟨u, u1, hu⟩ := group_action_of_lie_data n d p K x τ γ Q u₀ w top hw hQ
  refine ⟨u * u₀, (map_mul _ _ _).trans_ne (mul_ne_zero u1 u0), fun F Ω _ _ _ _ _ T fg => ?_⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  choose S hS using hu Ω
  refine ⟨(hF F (insert (d : F)⁻¹ T) fg).toFinset.biUnion fun v => S (algebraMap F Ω ∘ v), fun y h z n0 => ?_⟩
  have ae : ∀ P : MvPolynomial (bounded_family_indices n d) ℚ, aeval (algebraMap F Ω ∘ y) P = algebraMap F Ω (aeval y P) := fun P =>
    (comp_aeval_apply y (algebraMap F Ω).toRatAlgHom P).symm
  obtain ⟨h', m'⟩ := hS (algebraMap F Ω ∘ fun a => aeval y (w a) / aeval y u₀) (algebraMap F Ω ∘ y) (fun P e => by rw [ae, z P e, map_zero])
    (by rw [ae]; exact (map_ne_zero _).2 n0) fun a => by rw [ae, ae, ← map_div₀]; rfl
  rw [exists_map_of_cone_preserving]
  exact ⟨h', Finset.mem_biUnion.2 ⟨_, (Set.Finite.mem_toFinset _).2 ⟨y, z, right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne n0), fun O o =>
    (g F O y d0 (o _ (Finset.mem_insert_self _ _))).1 (h O fun c t => o c (Finset.mem_insert_of_mem t)), fun _ => rfl⟩, m'⟩⟩

end SmoothHypersurfaces_1
