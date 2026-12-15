module
public import P.CoefficientField_M36851

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

private lemma mem_twisted_theta_ideal_iff (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ)
    (P : MvPolynomial (Der_100 g M) ℂ) :
    P ∈ twisted_theta_relation_ideal ℂ (RingHom.id ℂ) τ M σ ε ↔
      ∀ z, eval (fun c => ε c * the_102 M τ z (σ c)) P = 0 := by
  rw [twisted_theta_relation_ideal, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) = RingHom.id ℂ :=
    RingHom.ext fun _ => rfl
  have h := RingHom.congr_fun (comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
    (fun c z => ε c * the_102 M τ z (σ c)) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)) P
  rw [hc] at h
  have h' : (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
      (fun c z => ε c * the_102 M τ z (σ c)) P) z =
        eval (fun c => ε c * the_102 M τ z (σ c)) P := h
  rw [Pi.zero_apply, h']

private lemma mem_theta_ideal_iff_eval_zero (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (Der_100 g M) ℂ) :
    P ∈ twisted_theta_relation_ideal ℂ (RingHom.id ℂ) τ M (Equiv.refl _) (fun _ => 1) ↔
      ∀ z, eval (fun c => the_102 M τ z c) P = 0 := by
  rw [mem_twisted_theta_ideal_iff]
  simp only [one_mul, Equiv.refl_apply]

private lemma map_eval_eq_eval_map_1 (φ : ℂ →+* ℂ) (x : Der_100 g M → ℂ)
    (P : MvPolynomial (Der_100 g M) ℂ) :
    φ (eval x P) = eval (fun c => φ (x c)) (P.map φ) := by
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left]
  rfl

theorem polynomial_factor_condition_holds : coefficient_field_polynomial_factor_condition := by
  intro hhom hprime h_loc_11411 h_loc_4213 h_arg_8293 g M hM hg hM2 h_arg_11216 hlo_133 φ k hk hφ σ hσ τ hτ
  obtain ⟨τ', κ, hτ', h_loc_13536, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := hlo_133 φ k hk hφ σ hσ τ hτ
  set ε : Der_100 g M → ℂ := rank_condition_coefficient M k
  have h_loc_8260 : ∀ P : MvPolynomial (Der_100 g M) ℂ,
      (∀ z, eval (fun c => ε c * the_102 M τ' z (σ c)) (P.map (φ : ℂ →+* ℂ)) = 0) →
        ∀ z, eval (fun c => the_102 M τ z c) P = 0 := by
    intro P hP z
    obtain ⟨r, z', h_ne_zero_640⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings z
    have h0 := hhom g M τ' σ ε hg hM hτ' (P.map (φ : ℂ →+* ℂ)) hP r z'
    rw [← h_ne_zero_640] at h0
    have h1 : (φ : ℂ →+* ℂ) (eval (fun c => the_102 M τ z c) P) = 0 := by
      rw [map_eval_eq_eval_map_1]
      exact h0
    exact (map_eq_zero_iff (φ : ℂ →+* ℂ) φ.injective).1 h1
  refine ⟨τ', κ, hτ', h_loc_13536, fun P => ⟨?_, h_loc_8260 P⟩⟩
  set I := twisted_theta_relation_ideal ℂ (RingHom.id ℂ) τ M (Equiv.refl _) (fun _ => 1) with hI
  set J := twisted_theta_relation_ideal ℂ (RingHom.id ℂ) τ' M σ ε
  have hJI : J ≤ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I := by
    intro Q hQ
    have h_loc_11095 : (Q.map (φ.symm : ℂ →+* ℂ)).map (φ : ℂ →+* ℂ) = Q := by
      rw [MvPolynomial.map_map]
      have : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ :=
        RingHom.ext fun a => φ.apply_symm_apply a
      rw [this, MvPolynomial.map_id]
    have hmem : Q.map (φ.symm : ℂ →+* ℂ) ∈ I := by
      rw [hI, mem_theta_ideal_iff_eval_zero]
      apply h_loc_8260
      rw [h_loc_11095]
      exact (mem_twisted_theta_ideal_iff τ' σ ε Q).1 hQ
    rw [← h_loc_11095]
    exact Ideal.mem_map_of_mem _ hmem
  have hIp : I.IsPrime := hprime g M τ (Equiv.refl _) (fun _ => 1) hτ
  have h_prime_5 : J.IsPrime := hprime g M τ' σ ε hτ'
  have h_loc_9238 : (Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I).IsPrime := by
    have := Ideal.map_isPrime_of_equiv (MvPolynomial.mapEquiv (Der_100 g M) φ) (I := I)
    exact this
  have hind := h_arg_8293 (Der_100 g M) φ I (g + 1)
    (h_loc_11411 g M τ (Equiv.refl _) (fun _ => 1) hg hM2 h_arg_11216 hτ (fun _ => one_ne_zero)).1
  have hnot := (h_loc_11411 g M τ' σ ε hg hM2 h_arg_11216 hτ' (fun c => Complex.exp_ne_zero _)).2
  have heq : J = Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I :=
    h_loc_4213 (Der_100 g M) J _ (g + 1) h_prime_5 h_loc_9238 hJI hind hnot
  intro hP
  have h_mem_2304 : P ∈ I := by
    rw [hI, mem_theta_ideal_iff_eval_zero]
    exact hP
  have hPJ : P.map (φ : ℂ →+* ℂ) ∈ J := by
    rw [heq]
    exact Ideal.mem_map_of_mem _ h_mem_2304
  exact (mem_twisted_theta_ideal_iff τ' σ ε _).1 hPJ

end w_arith.AbelianHeights_1
