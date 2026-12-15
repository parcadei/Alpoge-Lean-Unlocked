module

public import P.Value_M57185

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
namespace IntermediateFieldRoots

open Polynomial IntermediateFieldAdjoin_2 FinitePolynomialIdentities

section Deriv

variable {k L : Type} [Field k] [Field L] [Algebra k L] (δ : Derivation k L L)

def polynomial_field_transform (q : L[X]) : L[X] := ∑ n ∈ Finset.range (q.natDegree + 1), monomial n (δ (q.coeff n))

theorem coeff_coefficient_derivation_1 (q : L[X]) (n : ℕ) : (polynomial_field_transform δ q).coeff n = δ (q.coeff n) := by
  rw [polynomial_field_transform, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun hn => by
    rw [if_pos rfl, coeff_eq_zero_of_natDegree_lt (by simp at hn; omega), map_zero])]
  exact if_pos rfl

theorem nat_degree_coefficient_derivation_le (q : L[X]) : (polynomial_field_transform δ q).natDegree ≤ q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
    rw [coeff_coefficient_derivation_1, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), map_zero]

theorem derivation_aeval_option {E : Type} [Field E] [Algebra k E] [Algebra L E] (D : Derivation k E E)
    (hD : ∀ c, D (algebraMap L E c) = algebraMap L E (δ c)) (u : E) (hu : D u = 0) (q : L[X]) :
    D (aeval u q) = aeval u (polynomial_field_transform δ q) := by
  rw [aeval_eq_sum_range, polynomial_field_transform, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [aeval_monomial, Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, hu, hD]
  simp [mul_comm]

end Deriv

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} (Y : GermEmbedding P)

theorem standard_monomial_eval (j : 𝓑.sta_100 ⊕ ι) (q : P.L[X]) :
    Y.pd j (aeval (Y.y 𝓑.t) q) = aeval (Y.y 𝓑.t) (polynomial_field_transform (P.pd j) q) :=
  derivation_aeval_option (P.pd j) (Y.pd j) (Y.pd_algebra_map j) _ (Y.partial_y_eq_zero j _) q

theorem partial_basis_expansion (j : 𝓑.sta_100 ⊕ ι) (a : Fin (𝓑.m + 1) → P.L[X]) :
    Y.pd j (exists_simultaneous_valuation_witness 𝓑 Y.y a) = exists_simultaneous_valuation_witness 𝓑 Y.y (fun l => polynomial_field_transform (P.pd j) (a l)) := by
  simp only [exists_simultaneous_valuation_witness, map_sum, Derivation.leibniz, Y.partial_y_eq_zero, standard_monomial_eval, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [mul_zero, zero_add, mul_comm]

theorem pderiv_mem (j : 𝓑.sta_100 ⊕ ι) {f : Y.E} (hf : f ∈ generated_field_subalgebra Y) : Y.pd j f ∈ generated_field_subalgebra Y := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨_, (partial_basis_expansion Y j a).symm⟩

def localRing_1 (𝔭 : Ideal (generated_field_subalgebra Y)) (h_prime_4 : 𝔭.IsPrime) : Subalgebra P.L Y.E where
  carrier := {f | ∃ s : generated_field_subalgebra Y, s ∉ 𝔭 ∧ (s : Y.E) * f ∈ generated_field_subalgebra Y}
  mul_mem' := by
    rintro f g ⟨s, hs, finite_place_sum_of_projective_image⟩ ⟨s', hs', hsg⟩
    refine ⟨s * s', h_prime_4.mul_notMem hs hs', ?_⟩
    have e : ((s * s' : generated_field_subalgebra Y) : Y.E) * (f * g) = (s * f) * (s' * g) := by push_cast; ring
    rw [e]
    exact mul_mem finite_place_sum_of_projective_image hsg
  add_mem' := by
    rintro f g ⟨s, hs, finite_place_sum_of_projective_image⟩ ⟨s', hs', hsg⟩
    refine ⟨s * s', h_prime_4.mul_notMem hs hs', ?_⟩
    have e : ((s * s' : generated_field_subalgebra Y) : Y.E) * (f + g) = s' * (s * f) + s * (s' * g) := by push_cast; ring
    rw [e]
    exact add_mem (mul_mem s'.2 finite_place_sum_of_projective_image) (mul_mem s.2 hsg)
  algebraMap_mem' c := ⟨1, (Ideal.ne_top_iff_one _).1 h_prime_4.ne_top, by
    simp⟩

theorem exists_local_fraction_representation {𝔭 : Ideal (generated_field_subalgebra Y)} {h_prime_4 : 𝔭.IsPrime} {f : Y.E} :
    f ∈ localRing_1 Y 𝔭 h_prime_4 ↔ ∃ s : generated_field_subalgebra Y, s ∉ 𝔭 ∧ (s : Y.E) * f ∈ generated_field_subalgebra Y := Iff.rfl

theorem mem_local_ring_of_mem_ring {𝔭 : Ideal (generated_field_subalgebra Y)} (h_prime_4 : 𝔭.IsPrime) {f : Y.E} (hf : f ∈ generated_field_subalgebra Y) :
    f ∈ localRing_1 Y 𝔭 h_prime_4 :=
  ⟨1, (Ideal.ne_top_iff_one _).1 h_prime_4.ne_top, by simpa using hf⟩

theorem pd_mem_local_ring (j : 𝓑.sta_100 ⊕ ι) {𝔭 : Ideal (generated_field_subalgebra Y)} (h_prime_4 : 𝔭.IsPrime) {f : Y.E}
    (hf : f ∈ localRing_1 Y 𝔭 h_prime_4) : Y.pd j f ∈ localRing_1 Y 𝔭 h_prime_4 := by
  obtain ⟨s, hs, finite_place_sum_of_projective_image⟩ := hf
  refine ⟨s * s, h_prime_4.mul_notMem hs hs, ?_⟩
  have e : ((s * s : generated_field_subalgebra Y) : Y.E) * Y.pd j f =
      s * Y.pd j (s * f) - Y.pd j (s : Y.E) * (s * f) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; push_cast; ring
  rw [e]
  exact sub_mem (mul_mem s.2 (pderiv_mem Y j finite_place_sum_of_projective_image)) (mul_mem (pderiv_mem Y j s.2) finite_place_sum_of_projective_image)

theorem mem_subalgebra_of_mem_all_local_rings {f : Y.E}
    (h : ∀ (𝔪 : Ideal (generated_field_subalgebra Y)) (h_ne_224 : 𝔪.IsMaximal), f ∈ localRing_1 Y 𝔪 h_ne_224.isPrime) : f ∈ generated_field_subalgebra Y := by
  let I : Ideal (generated_field_subalgebra Y) :=
    { carrier := {s | (s : Y.E) * f ∈ generated_field_subalgebra Y}
      add_mem' := fun {a b} ha hb => by
        change ((a + b : generated_field_subalgebra Y) : Y.E) * f ∈ generated_field_subalgebra Y
        push_cast; rw [add_mul]; exact add_mem ha hb
      zero_mem' := by change ((0 : generated_field_subalgebra Y) : Y.E) * f ∈ generated_field_subalgebra Y; simp
      smul_mem' := fun c {a} ha => by
        change ((c * a : generated_field_subalgebra Y) : Y.E) * f ∈ generated_field_subalgebra Y
        push_cast; rw [mul_assoc]; exact mul_mem c.2 ha }
  by_cases hI : I = ⊤
  · have : (1 : generated_field_subalgebra Y) ∈ I := hI ▸ Submodule.mem_top
    simpa [I] using this
  · obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨s, hs, finite_place_sum_of_projective_image⟩ := h M hM
    exact absurd (hIM finite_place_sum_of_projective_image) hs

theorem parameter_ne_of_index_ne {p q : 𝓑.sta_100 ⊕ ι} (h : p ≠ q) : P.x p 𝓑.t ≠ P.x q 𝓑.t := by
  intro he
  have h1 : LinearIndependent k ![(1 : K), 𝓑.t] := by
    rw [LinearIndependent.pair_iff]
    intro s u finite_family_of_valuation_bound
    by_cases hu : u = 0
    · subst hu
      simp only [zero_smul, add_zero, smul_eq_zero, one_ne_zero, or_false] at finite_family_of_valuation_bound
      exact ⟨finite_family_of_valuation_bound, rfl⟩
    · refine absurd ?_ 𝓑.transcendental
      have : 𝓑.t = algebraMap k K (-(s / u)) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one] at finite_family_of_valuation_bound
        rw [map_neg, map_div₀, eq_neg_iff_add_eq_zero, add_comm, div_add' _ _ _ ((_root_.map_ne_zero _).2 hu),
          mul_comm, finite_family_of_valuation_bound, zero_div]
      rw [this]
      exact isAlgebraic_algebraMap _
  have hli := P.independent p 2 _ h1
  have hmem : P.x p 𝓑.t ∈ P.fg_adjoin_and_is_transcendence_basis ({p}ᶜ : Set (𝓑.sta_100 ⊕ ι)) := he ▸
    IntermediateField.subset_adjoin _ _ (Set.mem_biUnion (Set.mem_compl_singleton_iff.2 (Ne.symm h)) ⟨_, rfl⟩)
  have hc : (P.x p ∘ ![(1 : K), 𝓑.t]) = ![P.x p 1, P.x p 𝓑.t] := by
    ext i; fin_cases i <;> rfl
  rw [hc, LinearIndependent.pair_iff] at hli
  have := (hli ⟨_, hmem⟩ (-1) (by
    change P.x p 𝓑.t * P.x p 1 + (-1 : P.L) * P.x p 𝓑.t = 0
    rw [map_one]; ring)).2
  exact absurd (congrArg Subtype.val this) (by simp)

theorem reduction_eq_aeval_sub (p : 𝓑.sta_100 ⊕ ι) : Y.exists_bounded_homogeneous_reduction p = aeval (Y.y 𝓑.t) (X - C (P.x p 𝓑.t)) := by
  simp [GermEmbedding.exists_bounded_homogeneous_reduction]

theorem coord_mem_local_ring (p : 𝓑.sta_100 ⊕ ι) : Y.exists_bounded_homogeneous_reduction p ∈ generated_field_subalgebra Y := reduction_eq_aeval_sub Y p ▸ aeval_mem_of_integral_coeffs Y _

theorem value_coordinate_difference (p q : 𝓑.sta_100 ⊕ ι) : value_1 Y q ⟨_, coord_mem_local_ring Y p⟩ = P.x q 𝓑.t - P.x p 𝓑.t := by
  have e : (⟨Y.exists_bounded_homogeneous_reduction p, coord_mem_local_ring Y p⟩ : generated_field_subalgebra Y) = ⟨_, aeval_mem_of_integral_coeffs Y (X - C (P.x p 𝓑.t))⟩ :=
    Subtype.ext (reduction_eq_aeval_sub Y p)
  rw [e, value_1, affine_point_eval_aeval]
  simp

def coordinate_relation_ideal (p : 𝓑.sta_100 ⊕ ι) : Ideal (generated_field_subalgebra Y) := RingHom.ker (value_1 Y p)

theorem point_ideal_is_maximal (p : 𝓑.sta_100 ⊕ ι) : (coordinate_relation_ideal Y p).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap P.L _ c, by simp⟩

theorem mem_ideal_iff_value_eq_zero {p : 𝓑.sta_100 ⊕ ι} {b : generated_field_subalgebra Y} : b ∈ coordinate_relation_ideal Y p ↔ value_1 Y p b = 0 :=
  RingHom.mem_ker

theorem ideal_map_injective_1 : Function.Injective (coordinate_relation_ideal Y) := by
  intro p q hpq
  by_contra h
  have hp : (⟨_, coord_mem_local_ring Y p⟩ : generated_field_subalgebra Y) ∈ coordinate_relation_ideal Y p := by
    rw [mem_ideal_iff_value_eq_zero, value_coordinate_difference, sub_self]
  rw [hpq, mem_ideal_iff_value_eq_zero, value_coordinate_difference, sub_eq_zero] at hp
  exact parameter_ne_of_index_ne (Ne.symm h) hp

theorem witness_mul_coeff {A : Type} [CommRing A] [Algebra k A] [Algebra P.L A] [IsScalarTower k P.L A]
    (φ : K →ₐ[k] A) (r : P.L[X]) (a : Fin (𝓑.m + 1) → P.L[X]) :
    exists_simultaneous_valuation_witness 𝓑 φ (fun l => r * a l) = aeval (φ 𝓑.t) r * exists_simultaneous_valuation_witness 𝓑 φ a := by
  simp [exists_simultaneous_valuation_witness, Finset.mul_sum, mul_assoc]

def point_factor (p : 𝓑.sta_100 ⊕ ι) : Y.E := exists_simultaneous_valuation_witness 𝓑 Y.y (fun l => C (P.x p (𝓑.dual l)))

theorem point_factor_mem_generated_subalgebra (p : 𝓑.sta_100 ⊕ ι) : point_factor Y p ∈ generated_field_subalgebra Y := ⟨_, rfl⟩

theorem log_scale_ceiling_sq (p : 𝓑.sta_100 ⊕ ι) : Y.kernel p = point_factor Y p / Y.exists_bounded_homogeneous_reduction p := by
  simp [GermEmbedding.kernel, point_factor, exists_simultaneous_valuation_witness, Algebra.smul_def]

theorem local_value_eq_one (p : 𝓑.sta_100 ⊕ ι) : value_1 Y p ⟨_, point_factor_mem_generated_subalgebra Y p⟩ = 1 := by
  refine (affine_eval_sum Y (P.x p) (fun l => C (P.x p (𝓑.dual l))) (point_factor_mem_generated_subalgebra Y p)).trans ?_
  rw [exists_simultaneous_valuation_witness]
  simp only [aeval_C, Algebra.algebraMap_self, RingHom.id_apply, ← map_mul, ← map_sum]
  rw [← map_one (P.x p), ← sum_basis_mul_dual 𝓑]
  simp only [map_sum, map_mul, mul_comm]

theorem exists_point_factor_remainder (p : 𝓑.sta_100 ⊕ ι) (b : generated_field_subalgebra Y) : ∃ c ∈ generated_field_subalgebra Y,
    (b : Y.E) * point_factor Y p - algebraMap P.L Y.E (value_1 Y p b) * point_factor Y p = Y.exists_bounded_homogeneous_reduction p * c := by
  set a := exists_embedding_tensor_retraction Y b
  set E : Fin (𝓑.m + 1) → P.L[X] := fun l => C (P.x p (𝓑.dual l))
  set v := value_1 Y p b
  have wed_100 : v = exists_simultaneous_valuation_witness 𝓑 (P.x p) a := rfl
  set δ : Fin (𝓑.m + 1) → P.L[X] := auxiliary_difference_polynomial 𝓑 a E - fun l => C v * E l
  have scaled_root_bound : ∀ c, (δ c).IsRoot (P.x p 𝓑.t) := by
    intro c
    have ht : ∀ q : k[X], eval (P.x p 𝓑.t) (q.map (algebraMap k P.L)) = P.x p (aeval 𝓑.t q) := fun q => by
      rw [derivation_aeval_eq_sum 𝓑 (L := P.L) (P.x p) q, coe_aeval_eq_eval]
    simp only [IsRoot, δ, Pi.sub_apply, eval_sub, eval_mul, eval_C, auxiliary_difference_polynomial, eval_finset_sum, E, wed_100, exists_simultaneous_valuation_witness,
      coe_aeval_eq_eval, ht]
    rw [sub_eq_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc, ← map_mul, basis_mul_dual_eq_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  refine ⟨exists_simultaneous_valuation_witness 𝓑 Y.y (fun c => δ c /ₘ (X - C (P.x p 𝓑.t))), ⟨_, rfl⟩, ?_⟩
  rw [reduction_eq_aeval_sub, ← witness_mul_coeff]
  simp_rw [mul_divByMonic_eq_iff_isRoot.2 (scaled_root_bound _)]
  rw [show δ = auxiliary_difference_polynomial 𝓑 a E - fun l => C v * E l from rfl, valuation_witness_reindex, ← siegel_interpolation_relation, basis_expansion_const_mul,
    show exists_simultaneous_valuation_witness 𝓑 Y.y a = b from valuation_witness_retraction Y b]
  rfl

end IntermediateFieldRoots
end Corollaries_1.Curves_1
