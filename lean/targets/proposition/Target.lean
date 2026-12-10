import Mathlib

open scoped BigOperators

universe u

variable {ι : Type u} {n : ℕ}

/-- Evaluate an integer row over the chosen ring. -/
private def wishpoolCRTRow (R : Type*) [Ring R] (a : ι → Fin n → ℤ) (i : ι) (x : Fin n → R) : R :=
  ∑ j, (a i j : R) * x j

private theorem wishpoolCRTRowAdd {R : Type*} [Ring R] (a : ι → Fin n → ℤ) (i : ι)
    (x y : Fin n → R) : wishpoolCRTRow R a i (x + y) = wishpoolCRTRow R a i x + wishpoolCRTRow R a i y := by
  simp only [wishpoolCRTRow, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private def wishpoolCRTRationalRow (a : ι → Fin n → ℤ) (i : ι) : Module.Dual ℚ (Fin n → ℚ) where
  toFun := wishpoolCRTRow ℚ a i
  map_add' := wishpoolCRTRowAdd a i
  map_smul' := by
    intro r x
    simp only [RingHom.id_apply, wishpoolCRTRow, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ r _

/-- The rational common kernel of the rows indexed by `S`. -/
private def wishpoolCRTCommonKernel (a : ι → Fin n → ℤ) (S : Finset ι) : Submodule ℚ (Fin n → ℚ) where
  carrier := {x | ∀ i ∈ S, wishpoolCRTRow ℚ a i x = 0}
  zero_mem' := by simp [wishpoolCRTRow]
  add_mem' := by
    intro x y hx hy i hi
    rw [wishpoolCRTRowAdd, hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro r x hx i hi
    change wishpoolCRTRationalRow a i (r • x) = 0
    rw [map_smul, show wishpoolCRTRationalRow a i x = 0 from hx i hi, smul_zero]

/-- The flats of the centralization, as rational subspaces. -/
private def wishpoolCRTRationalFlat (a : ι → Fin n → ℤ) :=
  {K : Submodule ℚ (Fin n → ℚ) // ∃ S : Finset ι, wishpoolCRTCommonKernel a S = K}

private def wishpoolCRTComplement (a : ι → Fin n → ℤ) (b : ι → ℤ) (m : ℕ) :=
  {z : Fin n → ZMod m // ∀ i, wishpoolCRTRow (ZMod m) a i z ≠ (b i : ZMod m)}

/-- The centralization bijection with the first CRT residue prescribed. -/
def wishpool_target_prop : Prop :=
  ∀ (ι : Type u) (n : ℕ) [Finite ι] (a : ι → Fin n → ℤ) (b : ι → ℤ),
    ∃ D : ℕ, 0 < D ∧
      ∀ p q : ℕ, 1 < p → 1 < q → p.Coprime q → p.Coprime D → q.Coprime D →
        ∃ e : wishpoolCRTComplement a b (p * q) ≃
          (Σ V : wishpoolCRTRationalFlat a,
            {x : Fin n → ZMod p // ∀ i : ι,
              (∀ v ∈ V.val, wishpoolCRTRow ℚ a i v = 0) → wishpoolCRTRow (ZMod p) a i x ≠ (b i : ZMod p)} ×
            {y : Fin n → ZMod q //
              (∀ i : ι, (∀ v ∈ V.val, wishpoolCRTRow ℚ a i v = 0) → wishpoolCRTRow (ZMod q) a i y = 0) ∧
              (∀ i : ι, ¬ (∀ v ∈ V.val, wishpoolCRTRow ℚ a i v = 0) → wishpoolCRTRow (ZMod q) a i y ≠ 0)}),
          ∀ z j, (e z).2.1.val j = (ZMod.cast (z.val j) : ZMod p)
