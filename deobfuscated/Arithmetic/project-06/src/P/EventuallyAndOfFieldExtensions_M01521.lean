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
  h.imp fun _ hA => ⟨hA.1, fun P hP => imp P (hA.2 P hP)⟩

theorem eve_100 (h : R.DifferentialCoordinateSystem Q) (h' : R.DifferentialCoordinateSystem Q') : R.DifferentialCoordinateSystem fun P => Q P ∧ Q' P := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨A', hA', h'⟩ := h'
  exact ⟨A ∩ A', inter_mem hA hA', fun P hP => ⟨h P (hP.mono fun _ => And.left), h' P (hP.mono fun _ => And.right)⟩⟩

theorem pri_100 (h : ∀ P, Q P) : R.DifferentialCoordinateSystem Q := ⟨Set.univ, univ_mem, fun P _ => h P⟩

theorem projective_point_condition_mono {p : Prop} (h : p → R.DifferentialCoordinateSystem Q) : R.DifferentialCoordinateSystem fun P => p → Q P := by
  by_cases hp : p
  · exact (h hp).mono fun _ hQ _ => hQ
  · exact pri_100 fun _ hp' => absurd hp' hp

theorem all {ι : Type*} [Countable ι] {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t, R.DifferentialCoordinateSystem (Q t)) :
    R.DifferentialCoordinateSystem fun P => ∀ t, Q t P := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact pri_100 fun _ => isEmptyElim
  obtain ⟨item, exists_theta_mem_mul_with_smul_identity⟩ := exists_surjective_nat ι
  choose A hA hQ using h
  obtain ⟨𝒢, -, field_condition_of_adjoint_spectrum, sub⟩ := R.exists_eventual_diagonal_family (fun m => A (item m)) fun m => hA _
  refine ⟨_, field_condition_of_adjoint_spectrum, fun P hP t => ?_⟩
  obtain ⟨m, rfl⟩ := exists_theta_mem_mul_with_smul_identity t
  refine hQ _ P ?_
  filter_upwards [hP, sub m] with i hi hm using hm _ hi

theorem exists_ball_differentiable_scaled_chart {ι : Type*} {s : Set ι} (hs : s.Countable) {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t ∈ s, R.DifferentialCoordinateSystem (Q t)) :
    R.DifferentialCoordinateSystem fun P => ∀ t ∈ s, Q t P :=
  have := hs.to_subtype
  (all fun t : s => h t t.2).mono fun _ hP t ht => hP ⟨t, ht⟩

theorem weighted_finset_estimate (h : R.DifferentialCoordinateSystem Q) : ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.exists_group_factorization i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.field_condition_of_adjoint_spectrum ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → Q P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨𝒢, exists_group_factorization, field_condition_of_adjoint_spectrum, sub⟩ := R.exists_eventual_diagonal_family (fun _ => A) fun _ => hA
  refine ⟨𝒢, exists_group_factorization, field_condition_of_adjoint_spectrum, fun P hP => hQ P ?_⟩
  filter_upwards [hP, sub 0] with i hi hm using hm _ hi
end DifferentialCoordinateSystem

theorem prime_sequence_coordinate_system {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.prime_scale_filter, q p) : R.DifferentialCoordinateSystem fun P =>
    ∃ ℓ : ℕ → Nat.Primes, ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i ∧ q (i, ℓ i) := by
  refine ⟨_, (R.eventually_prime_pair_iff.1 h).and R.eventually_mem_factorization, fun P hP => ?_⟩
  have pick : ∀ i, ∃ ℓ : Nat.Primes, (P i).Prime → P i = ℓ := fun i =>
    if hp : (P i).Prime then ⟨⟨P i, hp⟩, fun _ => rfl⟩ else ⟨⟨2, Nat.prime_two⟩, fun h => absurd h hp⟩
  choose ℓ hℓ using pick
  refine ⟨ℓ, ?_⟩
  filter_upwards [hP, index_tendsto_at_top.eventually_ge_atTop 1] with i hi blo_104
  have prime : (P i).Prime := (R.mem_exp_cover_of_bounds hi.2 blo_104).1
  exact ⟨hℓ i prime, (Subtype.ext (hℓ i prime) : ⟨P i, prime⟩ = ℓ i) ▸ hi.1 prime⟩

theorem eventual_factorization_system : R.DifferentialCoordinateSystem fun P => ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i := ⟨_, R.eventually_mem_factorization, fun _ h => h⟩

theorem affine_relations_of_eventual_factorization {P : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) : (PadicComplexValuation.fin P).AffineRelationSystem R := by
  have blo_104 := index_tendsto_at_top (R := R).eventually_ge_atTop 1
  refine ⟨?_, ⟨11, ?_⟩, fun _ e => by cases e⟩
  · filter_upwards [h, blo_104] with i hi blo_104 using (R.mem_exp_cover_of_bounds hi blo_104).1.two_le
  · filter_upwards [h, blo_104] with i hi blo_104
    have e : R.J i + 1 ≤ Real.exp (R.J i) := Real.add_one_le_exp _
    simp only [PadicComplexValuation.u, algebraic_relation_of_cofinite_specializations, Int.cast_natCast, Nat.abs_cast]
    calc (P i : ℝ) ≤ 2 * R.J i ^ 10 := (R.mem_exp_cover_of_bounds hi blo_104).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by gcongr <;> linarith
      _ = Real.exp (11 * R.J i) := by
        rw [← pow_succ', ← Real.exp_nat_mul]
        norm_num

theorem exists_local_affine_relation_system : R.DifferentialCoordinateSystem fun P => (PadicComplexValuation.fin P).AffineRelationSystem R := eventual_factorization_system.mono fun _ => affine_relations_of_eventual_factorization

end UltrafilterScale
end Ari_102.number_field_zeta_condition
