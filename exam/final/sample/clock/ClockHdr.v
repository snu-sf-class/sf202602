From CRIS.common Require Import CRIS.

Module ClockHdr.
  Definition mn := "Clock".
  Definition tick := fnsig "Clock.tick" (fntyp () ()).
  Definition now := fnsig "Clock.now" (fntyp () nat).
End ClockHdr.
