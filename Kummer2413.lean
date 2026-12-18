module

public import Kummer2413.GlobalDimension
public import Kummer2413.LocalTheorem
public import Kummer2413.RationalFibers
public import Kummer2413.RealClosure
public import Kummer2413.TraceArgument

/-! # The real-algebraic input for Kummer's Theorem 2.4.13 -/

public section

namespace Kummer

universe u

/-- At every real place, a uniformizer survives to first order on a
quasi-finite real fibered curve germ. -/
theorem dvrNonramification (R : Type u) [Field R] [IsRealClosed R] :
    DVRNonramification R :=
  dvrNonramification_of_integralResolvent
    (integralResolvent_of_extension exists_realClosed_extension R)

end Kummer
