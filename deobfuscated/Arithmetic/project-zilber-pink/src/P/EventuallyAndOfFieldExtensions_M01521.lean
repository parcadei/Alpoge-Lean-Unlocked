module
public import P.TendstoFstUltrafilter_M98904
public import P.PadicComplexValuation_M68977

@[expose] public section

open Filter Topology

namespace Ari_102.number_field_zeta_condition
namespace UltrafilterScale
variable {R : UltrafilterScale} {Q Q' : (ℕ → ℕ) → Prop}

def DifferentialCoordinateSystem (R : UltrafilterScale) (Q : (ℕ → ℕ) → Prop) : Prop :=
  ∃ A ∈ R.field_condition_of_adjoint_spectrum, ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), (i, P i) ∈ A) → Q P

namespace DifferentialCoordinateSystem

theorem mono (h : R.DifferentialCoordinateSystem Q) (imp : ∀ P, Q P → Q' P) : R.DifferentialCoordinateSystem Q' :=
  let ⟨A, hA, hQ⟩ := h
  ⟨A, hA, fun P hP => imp P (hQ P hP)⟩

theorem eve_100 (h : R.DifferentialCoordinateSystem Q) (h' : R.DifferentialCoordinateSystem Q') : R.DifferentialCoordinateSystem fun P => Q P ∧ Q' P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨B, hB, hQ'⟩ := h'
  exact ⟨A ∩ B, inter_mem hA hB,
    fun P hP => ⟨hQ P (hP.mono fun _ h => h.1), hQ' P (hP.mono fun _ h => h.2)⟩⟩

theorem pri_100 (h : ∀ P, Q P) : R.DifferentialCoordinateSystem Q := ⟨Set.univ, univ_mem, fun P _ => h P⟩

theorem projective_point_condition_mono {p : Prop} (h : p → R.DifferentialCoordinateSystem Q) : R.DifferentialCoordinateSystem fun P => p → Q P := by
  by_cases hp : p
  · exact (h hp).mono fun _ hQ _ => hQ
  · exact pri_100 fun _ h' => absurd h' hp

theorem all {ι : Type*} [Countable ι] {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t, R.DifferentialCoordinateSystem (Q t)) :
    R.DifferentialCoordinateSystem fun P => ∀ t, Q t P := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact pri_100 fun _ t => isEmptyElim t
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  choose A hA hQ using h
  obtain ⟨𝒢, -, h𝒢, combine_arithmetic_bounds⟩ := R.exists_eventual_diagonal_family (fun m => A (e m)) fun m => hA (e m)
  refine ⟨_, h𝒢, fun P hP t => ?_⟩
  obtain ⟨m, rfl⟩ := he t
  exact hQ _ P ((hP.and (combine_arithmetic_bounds m)).mono fun i hi => hi.2 _ hi.1)

theorem exists_ball_differentiable_scaled_chart {ι : Type*} {s : Set ι} (hs : s.Countable) {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t ∈ s, R.DifferentialCoordinateSystem (Q t)) :
    R.DifferentialCoordinateSystem fun P => ∀ t ∈ s, Q t P := by
  have : Countable s := hs.to_subtype
  exact (all (Q := fun (t : s) => Q t) fun t => h t t.2).mono fun P hP t ht => hP ⟨t, ht⟩

theorem weighted_finset_estimate (h : R.DifferentialCoordinateSystem Q) : ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.exists_group_factorization i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.field_condition_of_adjoint_spectrum ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → Q P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨𝒢, h_mem_156, h𝒢, combine_arithmetic_bounds⟩ := R.exists_eventual_diagonal_family (fun _ => A) fun _ => hA
  exact ⟨𝒢, h_mem_156, h𝒢, fun P hP => hQ P ((hP.and (combine_arithmetic_bounds 0)).mono fun i hi => hi.2 _ hi.1)⟩
end DifferentialCoordinateSystem

theorem prime_sequence_coordinate_system {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.prime_scale_filter, q p) : R.DifferentialCoordinateSystem fun P =>
    ∃ ℓ : ℕ → Nat.Primes, ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i ∧ q (i, ℓ i) := by
  classical
  have hprime : ∀ᶠ p in R.field_condition_of_adjoint_spectrum, p.2.Prime := R.eventually_mem_factorization.mono fun _ hp => (Finset.mem_filter.1 hp).2
  refine ⟨_, hprime.and (R.eventually_prime_pair_iff.1 h), fun P hP => ?_⟩
  refine ⟨fun i => if hi : (P i).Prime then ⟨P i, hi⟩ else ⟨2, Nat.prime_two⟩, hP.mono fun i hi => ?_⟩
  obtain ⟨hp, hq⟩ : (P i).Prime ∧ ∀ h : (P i).Prime, q (i, ⟨P i, h⟩) := hi
  simp only [hp, ↓reduceDIte]
  exact ⟨trivial, hq hp⟩

theorem eventual_factorization_system : R.DifferentialCoordinateSystem fun P => ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i :=
  ⟨_, R.eventually_mem_factorization, fun _ hP => hP⟩

theorem affine_relations_of_eventual_factorization {P : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) : (PadicComplexValuation.fin P).AffineRelationSystem R := by
  have blo_104 := index_tendsto_at_top (R := R) |>.eventually_ge_atTop 1
  refine ⟨h.mono fun i hi => (Finset.mem_filter.1 hi).2.two_le, ⟨11, ?_⟩, fun _ h' => PadicComplexValuation.noConfusion h'⟩
  filter_upwards [h, blo_104] with i hi hJi
  have hP : (P i : ℝ) ≤ 2 * R.J i ^ 10 := (R.mem_exp_cover_of_bounds hi hJi).2.2.1
  have h1 := Real.add_one_le_exp (R.J i)
  have hlo_156 : R.J i ^ 10 ≤ Real.exp (R.J i) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
  have hsplit : Real.exp (11 * R.J i) = Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  rw [hsplit]
  simp only [PadicComplexValuation.u, algebraic_relation_of_cofinite_specializations, Int.cast_natCast, Nat.abs_cast]
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ R.J i by linarith) 10]

theorem exists_local_affine_relation_system : R.DifferentialCoordinateSystem fun P => (PadicComplexValuation.fin P).AffineRelationSystem R := eventual_factorization_system.mono fun _ => affine_relations_of_eventual_factorization

end UltrafilterScale
end Ari_102.number_field_zeta_condition
