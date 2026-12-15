module
public import Mathlib

@[expose] public section

open NumberField

namespace com_125.Field

variable {L : Type*} [Field L] [NumberField L]

theorem exists_prime_power_separator {P : ℕ} (hP : P.Prime) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h_prime_20 : (P : 𝓞 L) ∈ 𝔓) (N : ℕ) :
    ∃ ε : 𝓞 L, ε - 1 ∈ 𝔓 ^ N ∧
      ∀ h_arg_14111 : Ideal (𝓞 L), h_arg_14111.IsPrime → (P : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ 𝔓 → ε ∈ h_arg_14111 ^ N := by
  classical
  have hP0 : (P : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne_zero
  have hlo_136 : Ideal.span {(P : 𝓞 L)} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  let s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(P : 𝓞 L)})).toFinset
  have h_loc_10564 : ∀ Q : Ideal (𝓞 L), Q.IsPrime → (P : 𝓞 L) ∈ Q → Q ∈ s := fun Q hQ hPQ =>
    Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hlo_136).mpr
      ⟨hQ, (Ideal.span_singleton_le_iff_mem _).mpr hPQ⟩)
  have h_mem_2448 : 𝔓 ∈ s := h_loc_10564 𝔓 inferInstance h_prime_20
  obtain ⟨ε, hε⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) id (fun _ => N)
    (fun Q hQ => UniqueFactorizationMonoid.prime_of_normalized_factor Q
      (Multiset.mem_toFinset.mp hQ))
    (fun _ _ _ _ hij => hij) (fun Q => if (Q : Ideal (𝓞 L)) = 𝔓 then 1 else 0)
  refine ⟨ε, by simpa using hε 𝔓 h_mem_2448, fun Q hQ hPQ eva_108 => ?_⟩
  simpa [eva_108] using hε Q (h_loc_10564 Q hQ hPQ)

end com_125.Field
