import P.ChainOfInjectiveReindexing_M50399
import P.EquivariantCoordinateAlgebra_M95339
import P.LevelLeOfParameterSubset_M57282

namespace is_dependent_over_set.IntegralPolynomials_4

open Complex ComplexArithmetic ComplexArithmetic.K int_106 Polynomial Matrix

theorem scaled_ball_mean_le_integral {q : ℕ} [Fact q.Prime] (ε : Alg_100 →+* PadicAlgCl q) (K : Equ_100) [NumberField K] :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ w : K, w ≠ 0 → ∃ z : ℤ, ‖ε w‖ = ρ ^ z := by
  let j : K →+* PadicAlgCl q := ε.comp (algebraMap K Alg_100)
  obtain ⟨π, hπ⟩ := (Int_102.pol_102 j).valuation_exists_uniformizer K
  refine ⟨‖j π⁻¹‖, not_le.1 fun k => ?_, fun w hw =>
    ⟨WithZero.log ((Int_102.pol_102 j).valuation K w), ?_⟩⟩
  · rw [← Int_102.valuation_le_one_iff_norm_le_one_1, map_inv₀, hπ, ← WithZero.exp_neg, ← WithZero.exp_zero,
      WithZero.exp_le_exp] at k
    omega
  · rw [map_inv₀, norm_inv, _root_.inv_zpow']
    exact Int_102.norm_eq_uniformizer_zpow j hπ hw

section
variable {n : Type}

theorem mem_lattice_iff_int_pair {a : auxiliary_index_type n} : a ∈ NondegenerateAdjointRepresentation n ↔ ∃ l : (n → ℤ) × (n → ℤ),
    a = (fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), Prod.ext (funext fun i => by simp [← hx]) (funext fun i => by simp [← hy])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp⟩, fun i _ => ⟨l.2 i, by simp⟩⟩

theorem chain_reindex_injective : Function.Injective (is_dependent_over_set.chain_of_injective_reindexing : auxiliary_index_type n → V n) := fun a b h =>
  Prod.ext (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i))
    (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i))

theorem mem_adjoint_representation_iff {a : auxiliary_index_type n} : a ∈ NondegenerateAdjointRepresentation n ↔ ∃ l, is_dependent_over_set.chain_of_injective_reindexing a = exists_kernel_vector_or_bounded_multiplier l :=
  mem_lattice_iff_int_pair.trans (exists_congr fun l => by
    rw [← chain_reindex_injective.eq_iff]
    exact Eq.congr_right (by ext <;> simp [is_dependent_over_set.chain_of_injective_reindexing, exists_kernel_vector_or_bounded_multiplier]))

theorem exists_preimage_of_is_rat {x : V n} (h : IsRat x) : ∃ a, is_dependent_over_set.chain_of_injective_reindexing a = x := by
  obtain ⟨m, l, m0, h⟩ := h
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m0
  refine ⟨(fun i => l.1 i / m, fun i => l.2 i / m), Prod.ext (funext fun i => ?_)
    (funext fun i => ?_)⟩
  · have : (m : ℝ) * x.1 i = l.1 i := congrFun (congrArg Prod.fst h) i
    simp [is_dependent_over_set.chain_of_injective_reindexing, ← this, m0]
  · have : (m : ℝ) * x.2 i = l.2 i := congrFun (congrArg Prod.snd h) i
    simp [is_dependent_over_set.chain_of_injective_reindexing, ← this, m0]

variable [Fintype n]

theorem exists_local_integral_of_valuation_mem (a : auxiliary_index_type n) : ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ NondegenerateAdjointRepresentation n := by
  classical
  have key : ∀ (x : ℚ) (m : ℕ), x.den ∣ m → m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x _ ⟨c, rfl⟩
    refine ⟨c * x.num, ?_⟩
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_,
    fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem adjoint_pairings_integral {a b : auxiliary_index_type n} (ha : a ∈ NondegenerateAdjointRepresentation n) (hb : b ∈ NondegenerateAdjointRepresentation n) :
    ∃ s t : ℤ, auxiliary_polynomial_substitution_1 a b = s ∧ b.1 ⬝ᵥ b.2 = t := by
  obtain ⟨x, rfl⟩ := mem_lattice_iff_int_pair.1 ha
  obtain ⟨y, rfl⟩ := mem_lattice_iff_int_pair.1 hb
  exact ⟨x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1, y.1 ⬝ᵥ y.2, by simp [auxiliary_polynomial_substitution_1, dotProduct], by simp [dotProduct]⟩

end

variable {σ : RingAut ℂ} {M : ℕ}
end is_dependent_over_set.IntegralPolynomials_4
