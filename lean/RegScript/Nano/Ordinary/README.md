# Ordinary instructions

[↑ Nano](../README.md)

Use [Packet](Packet.lean) and [Frame](Frame.lean) for the input layout. Follow
[Arm](Arm.lean) for instruction selection and [Commit](Commit.lean) for updates.

[Release](Release.lean) matches the row circuit to internal policy arms.
The copy arm has kind 21 and a zero [body charge](Row.lean). On the
active wire, `MOVE` is an unframed [JOIN](../../Extensions/StreamingSha.lean)
with one scalar selector. The [active scanner](../../ReleaseControl.lean)
treats the old `bD 15` encoding as a SUCCESS marker.
