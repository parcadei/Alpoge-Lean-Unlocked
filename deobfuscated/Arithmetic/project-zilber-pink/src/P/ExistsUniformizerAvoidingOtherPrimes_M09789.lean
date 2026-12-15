module
public import P.DifferentialCoverTransform_M59972

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field.IntegralBasisPrimeParameters.DedekindExtension_1

variable {L : Type} [Field L] [NumberField L]

theorem exists_uniformizer_avoiding_other_primes (q₀ : Nat.Primes) (𝔮 : Ideal (𝓞 L)) (h_loc_21654 : 𝔮.IsPrime) (hq : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔮) :
    ∃ π : 𝓞 L, π ∈ 𝔮 ∧ π ∉ 𝔮 ^ 2 ∧
      ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ 𝔮 → π ∉ 𝔯 := by
  classical
  have tan_101 : ((q₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 q₀.2.ne_zero
  have hI0 : Ideal.span {((q₀ : ℕ) : 𝓞 L)} ≠ ⊥ := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmem : ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 →
      𝔯 ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((q₀ : ℕ) : 𝓞 L)})).toFinset := by
    intro 𝔯 h_arg_778 hr
    exact Multiset.mem_toFinset.2
      ((Ideal.mem_normalizedFactors_iff hI0).2 ⟨h_arg_778, (Ideal.span_singleton_le_iff_mem _).2 hr⟩)
  have h_ne_206 : 𝔮 ≠ ⊥ := by
    rintro rfl
    exact tan_101 ((Submodule.mem_bot _).1 hq)
  obtain ⟨π₀, hπ₀, h_arg_2255⟩ := SetLike.exists_of_lt (Ideal.pow_lt_self 𝔮 h_ne_206 h_loc_21654.ne_top 2 le_rfl)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((q₀ : ℕ) : 𝓞 L)})).toFinset) id
    (fun 𝔯 => if 𝔯 = 𝔮 then 2 else 1)
    (fun 𝔯 h_arg_778 => UniqueFactorizationMonoid.prime_of_normalized_factor 𝔯 (Multiset.mem_toFinset.1 h_arg_778))
    (fun _ _ _ _ hij => hij)
    (fun 𝔯 => if (𝔯 : Ideal (𝓞 L)) = 𝔮 then π₀ else 1)
  have h_mem_2134 : y - π₀ ∈ 𝔮 ^ 2 := by simpa using hy 𝔮 (hmem 𝔮 h_loc_21654 hq)
  refine ⟨y, ?_, ?_, ?_⟩
  · have h1 : y - π₀ ∈ 𝔮 := Ideal.pow_le_self two_ne_zero h_mem_2134
    simpa using 𝔮.add_mem h1 hπ₀
  · intro hy2
    exact h_arg_2255 (by simpa using (𝔮 ^ 2).sub_mem hy2 h_mem_2134)
  · intro 𝔯 h_arg_778 hr eva_108 h_arg_8264
    have h1 : y - 1 ∈ 𝔯 := by simpa [eva_108] using hy 𝔯 (hmem 𝔯 h_arg_778 hr)
    have h2 : (1 : 𝓞 L) ∈ 𝔯 := by simpa using 𝔯.sub_mem h_arg_8264 h1
    exact h_arg_778.ne_top ((Ideal.eq_top_iff_one _).2 h2)

end com_125.Field.IntegralBasisPrimeParameters.DedekindExtension_1
